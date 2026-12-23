import Quasigroup.Panels

/-! A line configuration with separate budgets for small contractions
and long lists used only in rank measurements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Code
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}

structure Scene (R : Rank X) (h r n : ℕ) where
  K : ℕ
  M : ℕ
  l : ℕ
  support : 1 ≤ r
  window : r+10 ≤ n
  positive : 0 < l
  wide : R.Wide h K M l
  narrow : R.Narrow K l
  room : M < R.r univ
  steps : 10*slots h r + reserve h r ≤ K
  capacity : inputSize h r n + volume h r n + reserve h r ≤ M

namespace Scene
variable (D : R.Scene h r n) {P E S : Finset X} {W : List X} {x : X} {c : R.Code h r}

theorem rich : R.Rich h D.K D.M :=
  ⟨⟨D.l,D.positive,D.wide,D.narrow⟩,D.room⟩

include D in
theorem supply : R.Supply h r n :=
  ⟨D.support,D.K,D.M,D.rich,by have := D.steps; omega,D.capacity⟩

abbrev joint (D : R.Scene h r n) := D.supply.joint
abbrev point (D : R.Scene h r n) := D.supply.point

def InFlat (D : R.Scene h r n) (P : Finset X) (c : R.Code h r) :=
  ¬D.joint.Has ∅ c ∧ D.joint.Has (P.image D.point) c

include D in
theorem ranks : 10 ≤ n := by have := D.window; omega

include D in
theorem basic_bounds : r ≤ slots h r ∧ 2*h+1 ≤ slots h r ∧
    11*slots h r ≤ volume h r n ∧ 3*volume h r n ≤ inputSize h r n := by
  have e : r ≤ slots h r := Nat.le_mul_of_pos_left _ (by omega)
  have g : 2*h+1 ≤ slots h r := Nat.le_mul_of_pos_right _ D.support
  have w : 11*slots h r ≤ volume h r n := Nat.mul_le_mul_right _ (by have := D.ranks; omega)
  have u : volume h r n ≤ oldSize h r n := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact ⟨e,g,w,by unfold inputSize; omega⟩

include D in
theorem small_code (c : R.Code h r) : c.U.length ≤ volume h r n := by
  have bound := D.basic_bounds.2.2.1
  have := c.length
  omega

theorem loop_test (c : R.Code h r) : D.joint.Has ∅ c ↔ R.Has c.U.toFinset c.pt :=
  D.supply.panel_one c.fresh ⟨Subset.refl _,Subset.refl _⟩
    (by have := D.ranks; omega) (D.small_code c)

theorem supported (c : R.Code h r) : D.joint.Has (c.P.image D.point) c :=
  (D.supply.on_support c.fresh ⟨Subset.refl _,Subset.refl _⟩ (Subset.refl _)
    (by have := c.size; have := D.window; omega) (D.small_code c)).mpr c.support

include D in
theorem encode (size : P.card ≤ r) (le : P ∪ W.toFinset ⊆ E)
    (len : W.length ≤ 10*slots h r) (cap : E.card ≤ inputSize h r n)
    (old : R.Adds P W) (on : R.Has (P ∪ W.toFinset) x) (out : ¬ R.Has W.toFinset x) :
    ∃ d : R.Code h r, d.P = P ∧ R.Adds E d.U ∧
      R.Link (W.toFinset ∪ d.U.toFinset) x d.pt := by
  have cost : (∅ : Finset X).card + W.length + reserve h r ≤ D.K := by
    rw [card_empty,zero_add]
    exact (Nat.add_le_add_right len _).trans D.steps
  have bound : E.card + reserve h r ≤ D.M := by have := D.capacity; omega
  have h' := D.rich.move (S := ∅) (U := W) (z := x) (empty_subset _)
    (subset_union_right.trans le) (subset_union_left.trans le) cost bound size
    (by simpa using old) (by simpa using on) (by simpa using out)
  obtain ⟨V,v,short,fresh,mem,e⟩ := h'
  rw [cut_empty] at short
  rw [union_empty] at mem e
  let d : R.Code h r :=
    ⟨P,V,v,size,short,fresh.weaken (subset_union_left.trans le),mem,
      Or.inl (fun bad => e.other (bad.up subset_union_right))⟩
  exact ⟨d,rfl,fresh,e.toLink⟩

end Scene
end QIso.Geometry.Rank
