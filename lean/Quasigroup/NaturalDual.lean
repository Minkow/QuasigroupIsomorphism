import Quasigroup.NaturalAxis
import Quasigroup.TwinTransportSlot
import Quasigroup.ParaDual

/-! The negative half of the doubled representation supplies the entire additive prime-field dual, also for fields of degree divisible by the characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

open BlockTest
variable {X : Type t} [AddCommGroup X] [Module (ZMod p) X]
  [Finite K] [Module (ZMod p) K] [CharP K p]
  (faith : Function.Injective ρ) (full : Full ρ)
  (many : 15 ≤ Fintype.card I) (size : halfRank p I K ≤ m)
  (σ : G →* AddAut X) (e : (I → K) ≃+ X)

def pullCovector {V : Type j} [AddCommGroup V] (p : ℕ) (u : V ≃+ X) :
    Covector p V ≃+ Covector p X where
  toFun f := f.comp u.symm.toAddMonoidHom
  invFun f := f.comp u.toAddMonoidHom
  left_inv f := AddMonoidHom.ext fun x => DFunLike.congr_arg f (u.symm_apply_apply x)
  right_inv f := AddMonoidHom.ext fun x => DFunLike.congr_arg f (u.apply_symm_apply x)
  map_add' _ _ := rfl

variable {ψ : K →+ ZMod p} (one : ψ 1 = 1)

def dualCoordinates : (I → K) ≃+ Covector p X :=
  ((shape K).second one).trans (pullCovector p e)

omit [Module (ZMod p) X] [CharP K p] in
theorem dual_eval (v : I → K) (x : X) : dualCoordinates e one v x = ψ (e.symm x ⬝ᵥ v) := rfl

def onDual (law : ∀ g v, e (ρ g *ᵥ v) = σ g (e v)) :
    Slot (axis ρ faith full many size) (dualAction p σ) := by
  let t := (SmallIndex.coordinate p K).choose_spec
  refine negative ρ faith full many size _ (dualCoordinates e t) ?_
  intro g v
  apply AddMonoidHom.ext
  intro x
  rw [dual_eval,dual_value,dual_eval,dotProduct_mulVec,vecMul_transpose]
  congr 2
  apply e.injective
  rw [law,e.apply_symm_apply,e.apply_symm_apply]

end QIso.Twins.Natural
