import Quasigroup.CliffordMotion

/-! Conjugating an intertwining map transports an isomorphism of submodules. The movement of a coefficient cancels between the two conjugations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

namespace Motion
variable (A : Motion G R V) {S T : Submodule R V}

def slide (g : G) (S : Submodule R V) : S ≃+ A.move g S where
  toFun x := ⟨A.act g x.val,by rw [mem_move,cancel]; exact x.property⟩
  invFun x := ⟨A.act g⁻¹ x.val,x.property⟩
  left_inv x := Subtype.ext (A.cancel _ _)
  right_inv x := Subtype.ext (A.cancel' _ _)
  map_add' x y := Subtype.ext (map_add _ _ _)

theorem reverse_smul (g : G) (r s : R) (t : ∀ x, A.act g⁻¹ (r • x) = s • A.act g⁻¹ x)
    (y : V) : A.act g (s • y) = r • A.act g y := by
  have h := t (A.act g y)
  rw [cancel] at h
  rw [←h,cancel']

def change (g : G) (e : S ≃ₗ[R] T) : A.move g S ≃ₗ[R] A.move g T where
  toAddEquiv := ((A.slide g S).symm.trans e.toAddEquiv).trans (A.slide g T)
  map_smul' r x := by
    obtain ⟨s,h⟩ := A.moves g⁻¹ r
    have d : (A.slide g S).symm (r • x) = s • (A.slide g S).symm x :=
      Subtype.ext (h _)
    change A.slide g T (e ((A.slide g S).symm (r • x))) =
      r • A.slide g T (e ((A.slide g S).symm x))
    rw [d,map_smul]
    exact Subtype.ext (A.reverse_smul g r s h _)

theorem move_component_le (g : G) (S : Submodule R V) :
    A.move g (isotypicComponent R V S) ≤ isotypicComponent R V (A.move g S) := by
  change A.push g (sSup _) ≤ _
  rw [OrderIso.map_sSup]
  refine iSup₂_le ?_
  rintro T ⟨e⟩
  exact le_sSup ⟨A.change g e⟩

theorem move_component (g : G) (S : Submodule R V) :
    A.move g (isotypicComponent R V S) = isotypicComponent R V (A.move g S) := by
  apply le_antisymm (A.move_component_le g S)
  apply (A.push g⁻¹).le_iff_le.mp
  change A.move g⁻¹ _ ≤ A.move g⁻¹ (A.move g _)
  rw [move_move]
  exact (A.move_component_le g⁻¹ (A.move g S)).trans
    (congrArg (fun U : Submodule R V => isotypicComponent R V U) (A.move_move g S)).le

theorem is_component (g : G) {S : Submodule R V} (h : S ∈ isotypicComponents R V) :
    A.move g S ∈ isotypicComponents R V := by
  obtain ⟨T,k,rfl⟩ := h
  exact ⟨_,A.simple g T k,A.move_component g T⟩

end Motion

end QIso.Clifford

