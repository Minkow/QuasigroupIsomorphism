import Quasigroup.LineTest

/-! Uniform parameters for a marked component. The rank is pulled
back from the full marked set. We pay for avoidance there. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {Q : Rank Y} {i : X ↪ Y} {C b d s a j p k : ℕ}

structure Region (Q : Rank Y) (i : X ↪ Y) (C b d : ℕ) : Prop where
  lower : 2 ≤ C
  length : b+4 ≤ d
  mass : Fintype.card Y ≤ C^2*Fintype.card X
  gap : 2*C^d ≤ Fintype.card X
  small : ∀ T : Finset Y, T.card < d → tally (Q.Has T) ≤ C^(T.card+1)
  spare : ∀ u k : ℕ, u+k ≤ b+3 → 2*C^(price u k)*(k*C^d) ≤ Fintype.card Y

namespace Region

omit [DecidableEq X] in
theorem from_size (hc : 2 ≤ C) (size : b+4 ≤ d) (cap : d ≤ s)
    (arity : b+3 ≤ p) (bound : p^2 ≤ s)
    (mass : Fintype.card Y ≤ C^2*Fintype.card X)
    (big : (C*s)^(100*s) ≤ Fintype.card Y)
    (small : ∀ T : Finset Y, T.card < d → tally (Q.Has T) ≤ C^(T.card+1)) :
    Region Q i C b d := by
  have hs : 0 < s := by omega
  have le : C ≤ C*s := Nat.le_mul_of_pos_right _ hs
  have h : 2*C^d ≤ Fintype.card X := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (show 0 < C by omega) 2)
    calc
      _ ≤ C^2*(C*C^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
      _ = C^(2+(d+1)) := by rw [pow_add,pow_succ' C d]
      _ ≤ (C*s)^(100*s) :=
        (Nat.pow_le_pow_left le _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ C^2 * Fintype.card X := big.trans mass
  refine ⟨hc,size,mass,h,small,?_⟩
  exact fun u k hu => (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) cap))).trans (density_slack hc hs bound (hu.trans arity) big)

variable (D : Region Q i C b d) {E S B : Finset X} {L q : List X} {f : List X → Prop}
include D

omit [DecidableEq X] in
theorem pos : 0 < Fintype.card Y := by
  have := D.lower
  exact (show 0 < Fintype.card X from (Nat.mul_pos (by decide : 0 < 2)
    (pow_pos (by omega : C > 0) d)).trans_le D.gap).trans_le (Fintype.card_le_of_injective _ i.injective)

theorem span (size : E.card < d) : tally ((Q.pull i).Has E) ≤ C^(E.card+1) := by
  have eq := card_image_of_injective E i.injective
  exact (component_span i Q E).trans ((D.small _ (eq.trans_lt size)).trans_eq (by rw [eq]))

theorem rank_bound : d ≤ (Q.pull i).r univ := by
  by_contra! h
  obtain ⟨B,_,free,full⟩ := Rank.Scene.supporting_basis (Q.pull i) univ
  have lo : B.card < d := free.symm.trans_lt (full.same ((Q.pull i).spans_of_subset
    (subset_univ B)) |>.trans_lt h)
  have eq : tally ((Q.pull i).Has B) = Fintype.card X := by
    unfold tally
    rw [filter_true_of_mem full,card_univ]
  have c := D.lower
  have hi := eq.symm.le.trans ((D.span lo).trans (Nat.pow_le_pow_right (by omega) lo))
  have := D.gap
  have := pow_pos (by omega : 0 < C) d
  omega

theorem many (rule : Captures C a j Q (S.image i) (liftTest i f))
    (arity : a+j ≤ b+3) (size : E.card+k ≤ d)
    (length : q.length+k = j) (len : L.length = k) (witness : f (L ++ q))
    (fresh : (Q.pull i).Adds (q.toFinset ∪ S) L) :
    Fintype.card Y^k ≤ 2*C^(price (a+q.length) k)*remaining (Q.pull i) E f q k := by
  have := D.lower
  exact many_component rule (fun T ht => (D.small T (ht.trans_le size)).trans
    (Nat.pow_le_pow_right (by omega) (ht.trans_le size))) D.pos (D.spare _ _ (by omega))
    length len witness fresh

theorem after_cut {h : ℕ} (size : B.card+2*h ≤ b) :
    ((Q.pull i).cut B).SmallFlats h (Rank.flatPrice C b h) := by
  intro S hs
  have hi := card_union_le S B
  have := D.length
  have := D.lower
  have eq : ((Q.pull i).cut B).Has S = (Q.pull i).Has (S ∪ B) :=
    funext fun _ => propext (Rank.cut_has ..)
  rw [eq]
  exact (D.span (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega))

end Region
end QIso.Geometry
