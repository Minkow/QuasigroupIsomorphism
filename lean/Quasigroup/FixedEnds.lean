import Quasigroup.ComponentBound

/-! The fixed-endpoint test suffices for both blocks in (F12).
The other endpoint is one of the entries to be avoided. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Prefix Rank
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {Q : Rank Y} {i : X ↪ Y} {C b d j h l r n : ℕ} {B S E : Finset X} {x y : X}

def FixedEnds (Q : Rank Y) (i : X ↪ Y) (C b : ℕ) : Prop :=
  ∀ (x y : X) (j l : ℕ), j ≤ b → l+2 ≤ C^(b+3) →
    ∃ a ≤ 3, Captures C a j Q (({x,y} : Finset X).image i)
      (liftTest i ((Q.pull i).Long x y l))

theorem price_mono {a w : ℕ} (le : a ≤ w) (k : ℕ) : price a k ≤ price w k :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _

namespace Region
variable (G : Region Q i C b d) (test : FixedEnds Q i C b)

include G test in
theorem block_bound {T : List X} {u : Fin l → X}
    (line : l+2 ≤ C^(b+3)) (base : (Q.pull i).r B = B.card)
    (free : ((Q.pull i).cut B).r S = S.card) (pair : ((Q.pull i).cut B).Apart S x y)
    (fit : B.card+S.card+h ≤ b) (space : B.card+E.card+h ≤ d)
    (length : T.length = h) (g : ((Q.pull i).cut B).Adds (insert x (insert y S)) T)
    (fan : ((Q.pull i).cut B).Fan (T.toFinset ∪ S) x y u) :
    Fintype.card Y^h ≤ blockPrice C b h*tally (((Q.pull i).cut B).Block S E x y l (h := h)) := by
  have sz := start_size S B
  obtain ⟨a,ha,rule⟩ := test x y ((start S B).length+h) l (by omega) line
  obtain ⟨ok,fresh⟩ := long_after base free ((subset_insert _ _).trans (subset_insert _ _))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) pair g fan
  have lim := card_union_le E B
  have lo := G.many (E := E ∪ B) rule (by omega) (by omega) rfl length ok fresh
  have hc := G.lower
  refine lo.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (price_mono (by omega) h))) ?_)
  exact tally_mono fun _ z => block_from_long z.1 z.2

include G test in
theorem abundant (D : ((Q.pull i).cut B).Scene h r n) (line : D.l+2 < C^3)
    (base : (Q.pull i).r B = B.card) (size : B.card+2*h ≤ b) :
    ((Q.pull i).cut B).Abundant h D.l (Fintype.card Y) (blockPrice C b h) := by
  intro S E sub free ss se x xe y ye pair
  obtain ⟨_,slots',vol,inp⟩ := D.basic_bounds
  have := D.steps
  have := D.capacity
  have := D.room
  obtain ⟨T,u,len,fresh,fan⟩ := D.wide.exact_length sub xe ye pair
    (by omega) (by omega) (by omega)
  have := G.lower
  have := G.length
  exact G.block_bound test (line.le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    base free pair (by omega) (by omega) len
    (fresh.weaken (insert_subset xe (insert_subset ye sub))) fan

include G test in
theorem pair_estimate (D : ((Q.pull i).cut B).Scene h r n) (line : D.l+2 < C^3)
    (base : (Q.pull i).r B = B.card) (size : B.card+2*h ≤ b) (fit : 4*h+4 ≤ n)
    (hb : 10 ≤ b) (margin : b+2*h+3 ≤ d) {P : Finset (((Q.pull i).cut B).Code h r)}
    (two : ∀ c ∈ P, D.OnPair c) (inj : Set.InjOn (D.joint.direction ∅) ↑P) :
    P.card ≤ Fintype.card Y*C^(3*(2*h+1)*(b+(2*h+1))) := by
  have hc := G.lower
  have small : 2*flatPrice C b h ≤ Fintype.card X :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))).trans G.gap
  exact D.f12 fit hc hb line (Fintype.card_le_of_injective _ i.injective) G.mass small
    (G.abundant test D line base size) (G.after_cut size) two inj

end Region
end QIso.Geometry
