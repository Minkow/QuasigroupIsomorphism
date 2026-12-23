import Quasigroup.SearchSource
import Quasigroup.Visible

/-! Locate the last nonzero derived image by testing its generators.
A nonsoluble kernel in the presenting group does not affect termination. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Search
open Subgroup Linear Cross
universe u v w r
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {π : G →* Q}
    {B L U X Z : Subgroup G} {A R : Subgroup Q}
    {M : Type w} [AddCommGroup M] {ρ : Rep G M} {N a p b : ℕ}

open Short Schreier
variable {J : Type r} [Group J] {S T V : List J}

namespace Source
variable (s : Source J G b)

variable (test : G → Bool) (ok : ∀ g, test g = true ↔ g ∈ π.ker)

def dark (T : List J) := T.all fun x => test (s.proj x)

include ok in
theorem dark_iff (T : List J) :
    s.dark test T = true ↔ (s.image T).map π = ⊥ := by
  rw [Subgroup.map_eq_bot_iff,s.under,dark,List.all_eq_true]
  exact forall_congr' fun _ => forall_congr' fun _ => ok _

def last : ℕ → List J → List J
  | 0,T => T
  | n+1,T =>
    let U := NormalList.derive s.member s.gens b T
    if s.dark test U then T else last n U

variable [Finite J] [Finite Q] [IsSolvable Q]

include ok in
theorem last_ok (n : ℕ) (T : List J) [(groupOf T).Normal] (short : T.length ≤ b)
    (live : (s.image T).map π ≠ ⊥)
    (room : Nat.card ((s.image T).map π) < 2^(n+1)) :
    let V := s.last test n T
    V.length ≤ b ∧ (groupOf V).Normal ∧ s.image V ≤ s.image T ∧
      (s.image V).map π ≠ ⊥ ∧ ⁅(s.image V).map π,(s.image V).map π⁆ = ⊥ := by
  induction n generalizing T with
  | zero =>
    haveI := (Subgroup.nontrivial_iff_ne_bot _).mpr live
    exact (Finite.one_lt_card.not_ge (Nat.le_of_lt_succ room)).elim
  | succ n ih =>
    let U := NormalList.derive s.member s.gens b T
    obtain ⟨gen,e,k⟩ := s.derived T
    have d : (s.image U).map π = ⁅(s.image T).map π,(s.image T).map π⁆ := by
      rw [show s.image U = _ from e,map_commutator]
    haveI : (groupOf U).Normal := by rw [show groupOf U = _ from gen]; infer_instance
    haveI : (s.image T).Normal := s.normal
    have lower : s.image U ≤ s.image T := e.le.trans (commutator_le_left ..)
    have strict : (s.image U).map π < (s.image T).map π := by
      rw [d]
      exact Overlap.strict_derived _ live
    have cap := Short.doubles strict
    rw [pow_succ' _ (n+1)] at room
    have cost := Nat.lt_of_mul_lt_mul_left (cap.trans_lt room)
    rw [last]
    dsimp only
    by_cases zero : s.dark test U = true
    · rw [if_pos zero]
      exact ⟨short,inferInstance,le_rfl,live,d.symm.trans ((s.dark_iff test ok U).mp zero)⟩
    rw [if_neg zero]
    obtain ⟨t,r,l,a,c⟩ := ih U k (mt (s.dark_iff test ok U).mpr zero) cost
    exact ⟨t,r,l.trans lower,a,c⟩

end Source

end QIso.Soluble.Search
