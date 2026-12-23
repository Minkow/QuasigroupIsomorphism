import Quasigroup.PrimeCutsInput

/-! Construct each local input from an additive representation of the original group. Faithfulness is required only on its image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  [FiniteDimensional (ZMod p) V]

def fromAction (p : ℕ) [Fact p.Prime] {V : Type u} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V] (ρ : G →* AddAut V) :
    Input G where
  p := p
  X := ρ.range
  V := V
  view := ρ.rangeRestrict
  onto := ρ.rangeRestrict_surjective
  act := DistribMulAction.compHom V ρ.range.subtype
  faithful := by
    intro x y e
    exact Subtype.ext (AddEquiv.ext fun z => DFunLike.congr_fun e z)

def forget (ρ : G →* (V ≃ₗ[ZMod p] V)) : G →* AddAut V where
  toFun x := (ρ x).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

def fromLinear (ρ : G →* (V ≃ₗ[ZMod p] V)) := fromAction p (forget ρ)

theorem original (ρ : G →* (V ≃ₗ[ZMod p] V)) :
    (fromLinear ρ).view.ker = ρ.ker := by
  ext x
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
  constructor
  · intro e
    exact LinearEquiv.ext fun v => DFunLike.congr_fun
      (congrArg (fun y : (forget ρ).range => y.val) e) v
  intro e
  change (forget ρ).rangeRestrict x = 1
  apply Subtype.ext
  change (ρ x).toAddEquiv = _
  rw [e]
  rfl

theorem volume_one (ρ : G →* (V ≃ₗ[ZMod p] V)) :
    (fromLinear ρ).p ^ (fromLinear ρ).d = Nat.card V := (Input.size _).symm

end QIso.PrimeCuts

