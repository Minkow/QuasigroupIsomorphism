import Quasigroup.LineScalars
import Quasigroup.CrossingCount

/-! The field-order inequality follows from (F11) with an empty
precontraction, without using a choice of global field coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene.Model
open Finset Function
universe u v w
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P : Finset X} {K : Type v} [DivisionRing K] [Fintype K]
    {V : Type w} [AddCommGroup V] [Module K V]
    (F : D.Model P K V) {x y : X}

include F

theorem interior_bound (fit : 4*h+4 ≤ n) (hx : x ∈ P) (hy : y ∈ P) (pair : R.Apart ∅ x y) :
    Fintype.card K - 1 ≤ 2*D.l := by
  have a := D.contains hx pair.left
  have b := D.contains hy pair.symm.left
  have ab : D.joint.Apart ∅ (D.point x) (D.point y) := by
    simpa using (D.original_pair (S := ∅) (by rw [card_empty]; omega)).mpr pair
  let A := {k : K // k ≠ 0}
  choose c good inner t tn eq using fun k : A => F.along a b ab k.val k.property
  have inj : Injective (D.joint.direction ∅ ∘ c) := by
    intro i j e
    exact Subtype.ext (F.distinguish a b ab (good i) (good j) (tn i) (eq i) (eq j)
      (direction_iff.mp e))
  have hn : Fintype.card A = Fintype.card K - 1 := by
    exact (Fintype.card_subtype_compl (fun k : K => k = 0)).trans
      (by rw [Fintype.card_subtype_eq])
  rw [← hn,← card_univ,← card_image_of_injective _ inj.of_comp]
  apply D.completed_line (S := ∅) (by simp) fit pair
  · intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    simpa using inner k
  · rw [image_empty]
    intro x hx y hy e
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    exact congrArg c (inj e)

theorem field_order {C : ℕ} (fit : 4*h+4 ≤ n) (hx : x ∈ P) (hy : y ∈ P)
    (pair : R.Apart ∅ x y) (line : D.l + 2 < C^3) : Fintype.card K < 2*C^3 := by
  have := F.interior_bound fit hx hy pair
  omega

end QIso.Geometry.Rank.Scene.Model
