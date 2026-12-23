import Quasigroup.FormScanEncode
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two regular invariant pairings differ by an additive operator on the first variable commuting with the group. The dual map need not be linear in that variable. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} {Z W : Y → Y → K}
set_option maxHeartbeats 650000

namespace Regular
variable (r : Regular ρ Z) (s : Regular ρ W)

def dual : Y →+ Module.Dual K Y :=
  AddMonoidHom.mk' (fun x => (⟨⟨Z x,r.right x⟩,fun c y => r.scale c x y⟩ : Y →ₗ[K] K))
    (fun x y => LinearMap.ext (r.left x y))

theorem injective : Function.Injective r.dual :=
  (injective_iff_map_eq_zero _).mpr fun x h => r.reg x (fun y => DFunLike.congr_fun h y)

variable [Finite Y]
theorem bijective : Function.Bijective r.dual := by
  letI : FiniteDimensional K Y := Module.Finite.of_finite
  let e : Module.Dual K Y ≃ₗ[K] Y :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have onto := Finite.surjective_of_injective (e.injective.comp r.injective)
  refine ⟨r.injective,fun f => ?_⟩
  obtain ⟨x,h⟩ := onto (e f)
  exact ⟨x,e.injective h⟩

noncomputable def pair := AddEquiv.ofBijective r.dual r.bijective
noncomputable def ratio := r.pair.symm.toAddMonoidHom.comp s.dual

theorem ratio_eq (x y : Y) : Z (r.ratio s x) y = W x y :=
  DFunLike.congr_fun (r.pair.apply_symm_apply (s.dual x)) y

theorem commutes (g : G) (x : Y) :
    r.ratio s (ρ g x) = ρ g (r.ratio s x) := by
  apply r.injective
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := (ρ g).surjective y
  change Z _ _ = Z _ _
  rw [r.ratio_eq s,s.fixed,r.fixed,r.ratio_eq s]

end Regular

end QIso.FormScan

