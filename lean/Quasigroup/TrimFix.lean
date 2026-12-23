import Quasigroup.TrimDiagonal

/-! Fixing both the small subspace and the associated projection characterizes the embedded special linear subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
  {k b : ℕ} (e : X ≃ₗ[K] (Fin k → K) × (Fin b → K))
set_option maxHeartbeats 500000
variable {g : X ≃ₗ[K] X} (d : g ∈ LinearEquiv.det.ker)
  (pt : ∀ y, g (e.symm (0,y)) = e.symm (0,y))
  (dual : ∀ x, (e (g x)).2 = (e x).2)

def firstBlock (g : X ≃ₗ[K] X) : Module.End K (Fin k → K) :=
  (LinearMap.fst K _ _).comp (e.toLinearMap.comp
    (g.toLinearMap.comp (e.symm.toLinearMap.comp (LinearMap.inl K _ _))))

include dual in
theorem block_image (v : Fin k → K) :
    e (g (e.symm (v,0))) = (firstBlock e g v,0) :=
  Prod.ext rfl (by rw [dual,e.apply_symm_apply])

include dual in
theorem block_inj : Function.Injective (firstBlock e g) := by
  intro a c h
  have q : e (g (e.symm (a,0))) = e (g (e.symm (c,0))) := by
    rw [block_image e dual,block_image e dual,h]
  exact congrArg Prod.fst (e.symm.injective (g.injective (e.injective q)))

include d pt dual in
theorem fixed [Finite K] : g ∈ (diag e).range := by
  let a := LinearEquiv.ofBijective (firstBlock e g)
    ((Finite.injective_iff_bijective).mp (block_inj e dual))
  have h : extend e a = g := by
    apply LinearEquiv.ext
    intro x
    have y : e.symm ((e x).1,0) + e.symm (0,(e x).2) = x := by
      rw [←map_add,Prod.mk_add_mk,add_zero,zero_add,e.symm_apply_apply]
    have t := congrArg g y
    rw [map_add,pt] at t
    apply e.injective
    rw [extend_apply,←t,map_add,block_image e dual,e.apply_symm_apply,Prod.mk_add_mk,zero_add,add_zero]
    rfl
  rw [MonoidHom.mem_ker,←h,extend_det] at d
  have l : LinearMap.det a.toLinearMap = 1 := by
    rw [←LinearEquiv.coe_det,d]; rfl
  let r : SpecialLinearGroup (Fin k) K :=
    ⟨LinearMap.toMatrix' a.toLinearMap,by rw [LinearMap.det_toMatrix',l]⟩
  refine ⟨r,?_⟩
  have u : SpecialLinearGroup.toLin' r = a := by
    apply LinearEquiv.toLinearMap_injective
    rw [SpecialLinearGroup.toLin'_to_linearMap]
    exact Matrix.toLin'_toMatrix' a.toLinearMap
  rw [diag,MonoidHom.comp_apply,u,h]

end QIso.Trim

