import Quasigroup.Stage

/-! Work on a generated subtable as a table in its own right.
Generation inside it and generation in the ambient table coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Table
open Finset
universe u v
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {P : Table α} {Q : Table β} {T : Finset α} {U : Finset β}

def restrict (P : Table α) {T : Finset α} (h : P.Closed ↑T) : Table ↥T where
  mul x y := ⟨P.mul x.val y.val,h x.property y.property⟩
  left x := Finite.injective_iff_bijective.mp fun _ _ e =>
    Subtype.ext ((P.left x.val).injective (congrArg Subtype.val e))
  right y := Finite.injective_iff_bijective.mp fun _ _ e =>
    Subtype.ext ((P.right y.val).injective (congrArg Subtype.val e))

theorem restrict_gen (h : P.Closed ↑T) (D : Set ↥T) :
    Subtype.val '' ((P.restrict h).gen D) = P.gen (Subtype.val '' D) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine hx (Subtype.val ⁻¹' P.gen (Subtype.val '' D)) ?_ ?_
    · exact fun _ _ a b => P.gen_closed _ a b
    exact fun y hy => P.seed _ ⟨y,hy,rfl⟩
  apply P.gen_le _ (Set.image_mono ((P.restrict h).seed D))
  rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  exact ⟨_,(P.restrict h).gen_closed D hx hy,rfl⟩

theorem gen_inside (h : P.Closed ↑T) (D : Set ↥T) :
    ((P.restrict h).gen D).ncard = (P.gen (Subtype.val '' D)).ncard := by
  rw [← restrict_gen h,Set.ncard_image_of_injOn Subtype.val_injective.injOn]

omit [Fintype α] in
theorem preimage_inside {D : Set α} (le : D ⊆ ↑T) :
    (Subtype.val : ↥T → α) '' (Subtype.val ⁻¹' D) = D := by
  ext x
  exact ⟨by rintro ⟨a,h,rfl⟩; exact h,fun h => ⟨⟨x,le h⟩,h,rfl⟩⟩

theorem all_inside (h : P.Closed ↑T) {D : Set α} (eq : P.gen D = ↑T) :
    (P.restrict h).gen (Subtype.val ⁻¹' D) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have t := restrict_gen h (Subtype.val ⁻¹' D)
  rw [preimage_inside ((P.seed D).trans_eq eq),eq] at t
  obtain ⟨y,hy,e⟩ := t.symm.subset (show x.val ∈ (↑T : Set α) from x.property)
  exact (Subtype.ext e : y = x) ▸ hy

theorem restrict_iso (h : P.Closed ↑T) (g : Q.Closed ↑U) {e : α ≃ β}
    (iso : P.Iso Q e) (ok : ∀ x, x ∈ T ↔ e x ∈ U) :
    (P.restrict h).Iso (Q.restrict g) (e.subtypeEquiv ok) :=
  fun x y => Subtype.ext (iso x.val y.val)

end QIso.Table
