import Quasigroup.TrimFactor
import Quasigroup.SupportedSL

/-! The determinant-one group on a direct summand. The determinant of the large block is taken over the specified extension field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Module Subgroup Matrix Cut
universe u v w z
variable {K : Type u} [Field K] {X : Type u} [AddCommGroup X] [Module K X]
  {k b : ℕ} (e : X ≃ₗ[K] (Fin k → K) × (Fin b → K))
set_option maxHeartbeats 500000

def extend : ((Fin k → K) ≃ₗ[K] (Fin k → K)) →* (X ≃ₗ[K] X) where
  toFun a := (e.trans (a.prodCongr (LinearEquiv.refl _ (Fin b → K)))).trans e.symm
  map_one' := by
    apply LinearEquiv.ext
    intro x
    exact e.symm_apply_apply x
  map_mul' a c := by
    apply LinearEquiv.ext
    intro x
    change e.symm (a (c (e x).1),(e x).2) =
      e.symm (a (e (e.symm (c (e x).1,(e x).2))).1,
        (e (e.symm (c (e x).1,(e x).2))).2)
    rw [e.apply_symm_apply]

theorem extend_apply (a : (Fin k → K) ≃ₗ[K] (Fin k → K)) (x : X) :
    e (extend e a x) = (a (e x).1,(e x).2) := e.apply_symm_apply _

theorem extend_inj : Function.Injective (extend e) := by
  intro a c h
  apply LinearEquiv.ext
  intro x
  have q := congrArg e (DFunLike.congr_fun h (e.symm (x,0)))
  rw [extend_apply,extend_apply,e.apply_symm_apply] at q
  exact congrArg Prod.fst q

theorem extend_det (a : (Fin k → K) ≃ₗ[K] (Fin k → K)) :
    LinearEquiv.det (extend e a) = LinearEquiv.det a := by
  let f := a.prodCongr (LinearEquiv.refl K (Fin b → K))
  have d : LinearEquiv.det (extend e a) = LinearEquiv.det f :=
    LinearEquiv.det_conj f e.symm
  rw [d]
  apply Units.ext
  rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
  change LinearMap.det (LinearMap.prodMap a.toLinearMap
    (LinearMap.id : Module.End K (Fin b → K))) = _
  rw [LinearMap.det_prodMap,LinearMap.det_id,mul_one]

def diag : SpecialLinearGroup (Fin k) K →* (X ≃ₗ[K] X) :=
  (extend e).comp SpecialLinearGroup.toLin'

theorem diag_inj : Function.Injective (diag e) :=
  (extend_inj e).comp SpecialLinearGroup.toLin'_injective

theorem diag_le : (diag e).range ≤ LinearEquiv.det.ker := by
  rintro _ ⟨a,rfl⟩
  rw [MonoidHom.mem_ker,diag,MonoidHom.comp_apply,extend_det]
  apply Units.ext
  rw [LinearEquiv.coe_det,SpecialLinearGroup.toLin'_to_linearMap,
    ← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
  exact a.property

end QIso.Trim

