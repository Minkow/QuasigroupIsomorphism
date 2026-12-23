import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Restrict to the kernel of a reference map and reduce modulo
its image. The rank bound uses only intersections and sums of
images, without choosing any minors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable [FiniteDimensional K A] [FiniteDimensional K D]

omit [FiniteDimensional K D] in
theorem dimension_image (f : A →ₗ[K] D) (L : Submodule K A) :
    finrank K (L.map f) + finrank K ↥(L ⊓ ker f) = finrank K L := by
  have h := (f.domRestrict L).finrank_range_add_finrank_ker
  rw [range_domRestrict,ker_domRestrict,←Submodule.finrank_map_subtype_eq L,Submodule.map_comap_subtype] at h
  exact h

omit [FiniteDimensional K A] in
theorem dimension_lift (T : Submodule K D) (W : Submodule K (D ⧸ T)) :
    finrank K (W.comap T.mkQ) = finrank K W + finrank K T := by
  have h := dimension_image T.mkQ (W.comap T.mkQ)
  rw [Submodule.map_comap_eq_of_surjective T.mkQ_surjective,Submodule.ker_mkQ,
    inf_eq_right.mpr (show T ≤ W.comap T.mkQ from fun x hx =>
      (show T.mkQ x ∈ W by rw [show T.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx]; exact W.zero_mem))] at h
  exact h.symm

def cut (y : A →ₗ[K] D) : (A →ₗ[K] D) →+ (ker y →ₗ[K] D ⧸ range y) :=
  AddMonoidHom.mk' (fun z => (range y).mkQ.comp (z.domRestrict (ker y))) (by
    intro z w
    ext x
    simp)

omit [FiniteDimensional K A] [FiniteDimensional K D] in
theorem cut_range (y z : A →ₗ[K] D) :
    range (cut y z) = ((ker y).map z).map (range y).mkQ := by
  change range ((range y).mkQ.comp (z.domRestrict (ker y))) = _
  rw [range_comp,range_domRestrict]

theorem halving (y z : A →ₗ[K] D) :
    finrank K (range y) + 2 * finrank K (range (cut y z)) ≤
      finrank K (range z) + finrank K (range (z+y)) := by
  let U := range z
  let V := range (z+y)
  let T := range y
  let Z := (ker y).map z
  have one : Z ≤ U ⊓ V := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨⟨a,rfl⟩,⟨a,by rw [add_apply,mem_ker.mp ha,add_zero]⟩⟩
  have two : T ≤ U ⊔ V := by
    rintro _ ⟨a,rfl⟩
    have h : z a ∈ U ⊔ V := (le_sup_left : U ≤ U ⊔ V) (show z a ∈ U from ⟨a,rfl⟩)
    have k : (z+y) a ∈ U ⊔ V := (le_sup_right : V ≤ U ⊔ V) (show (z+y) a ∈ V from ⟨a,rfl⟩)
    simpa only [add_apply,add_sub_cancel_left] using (U ⊔ V).sub_mem k h
  have i := (Submodule.finrank_map_le T.mkQ Z).trans (Submodule.finrank_mono one)
  have j := Submodule.finrank_mono (Submodule.map_mono (f := T.mkQ)
    (one.trans (inf_le_sup : U ⊓ V ≤ U ⊔ V)))
  have k := dimension_image T.mkQ (U ⊔ V)
  rw [Submodule.ker_mkQ,inf_eq_right.mpr two] at k
  have l := U.finrank_sup_add_finrank_inf_eq V
  rw [cut_range]
  change finrank K T + 2 * finrank K (Z.map T.mkQ) ≤ finrank K U + finrank K V
  omega

end QIso.SmallIndex
