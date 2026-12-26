import Supplement.Recognition.Displacement
import Supplement.LinearPair.Quotients
import Supplement.CentralLift

/-!
# Moving lines with a normal subgroup

A normal subgroup which moves one line acts transitively on all
lines. Only a shear fixing the initial line is needed. The statement
is uniform in the dimension and independent of perfection.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.SL
open _root_.Matrix (SpecialLinearGroup)
open Subgroup BlockTest Recognition
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K T : Type v} [Field K] [Group T] {N : Type} [Fintype N] [DecidableEq N]
  {i j k l : N} {π : SpecialLinearGroup N K →* T}

def coordinates :
    SpecialLinearGroup N K ≃* (LinearEquiv.det.ker : Subgroup ((N → K) ≃ₗ[K] (N → K))) := by
  have well (a : SpecialLinearGroup N K) :
      SpecialLinearGroup.toLin' a ∈ LinearEquiv.det.ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det,SpecialLinearGroup.toLin'_to_linearMap,
      ← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact a.property
  let f := SpecialLinearGroup.toLin'.codRestrict LinearEquiv.det.ker well
  refine MulEquiv.ofBijective f ⟨fun _ _ h =>
    SpecialLinearGroup.toLin'_injective (congrArg Subtype.val h),?_⟩
  intro g
  have d : LinearMap.det g.val.toLinearMap = 1 := by
    rw [←LinearEquiv.coe_det,MonoidHom.mem_ker.mp g.property]; rfl
  let r : SpecialLinearGroup N K :=
    ⟨LinearMap.toMatrix' g.val.toLinearMap,by rw [LinearMap.det_toMatrix',d]⟩
  refine ⟨r,Subtype.ext ?_⟩
  apply LinearEquiv.toLinearMap_injective
  exact _root_.Matrix.toLin'_toMatrix' g.val.toLinearMap

theorem apply_coordinates (g : SpecialLinearGroup N K) (x : N → K) :
    (coordinates g).val x = g • x := rfl

theorem central_of_lines {g : SpecialLinearGroup N K}
    (h : ∀ x : N → K, g • x ∈ (K ∙ x : Submodule K (N → K))) :
    g ∈ center (SpecialLinearGroup N K) := by
  obtain ⟨c,e⟩ := scalar_of_lines K (coordinates g).val.toLinearMap.toAddMonoidHom
    (fun a v => by change g • (a • v) = a • (g • v); exact Special.scale g a v) (fun x => by
      obtain ⟨a,b⟩ := Submodule.mem_span_singleton.mp (h x)
      exact ⟨a,b.symm⟩)
  change ∀ x : N → K, g • x = c • x at e
  apply mem_center_iff.mpr
  intro b
  apply Special.columns
  intro j
  rw [MulAction.mul_smul,MulAction.mul_smul,e,e,Special.scale]

variable {x y z : N → K} {g : SpecialLinearGroup N K}

theorem orbit [Finite K] (m : g ∈ π.ker)
    (h : g • x ∉ (K ∙ x : Submodule K (N → K))) (ny : y ≠ 0) :
    ∃ r ∈ π.ker, ∃ c : K, c ≠ 0 ∧ r • x = c • y := by
  by_cases k : y ∈ (K ∙ x : Submodule K (N → K))
  · obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp k
    have nz : a ≠ 0 := fun e => ny (by rw [e,zero_smul])
    exact ⟨1,π.ker.one_mem,a⁻¹,inv_ne_zero nz,by rw [one_smul,inv_smul_smul₀ nz]⟩
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  obtain ⟨u,t,f,c,b,d⟩ := projective_step p h k
  obtain ⟨r,e⟩ := coordinates.surjective (⟨u,t⟩ : (LinearEquiv.det.ker :
    Subgroup ((N → K) ≃ₗ[K] (N → K))))
  have app (v : N → K) : r • v = u v := by rw [←apply_coordinates,e]
  have fix : r • x = x := (app x).trans (f _ (Submodule.mem_span_singleton_self _))
  refine ⟨_,(inferInstance : π.ker.Normal).conj_mem g m r,c,b,?_⟩
  rw [MulAction.mul_smul,MulAction.mul_smul,show r⁻¹ • x = x from
    inv_smul_eq_iff.mpr fix.symm,app,d]

end QIso.Supplement.SL
