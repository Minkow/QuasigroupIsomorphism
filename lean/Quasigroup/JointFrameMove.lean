import Quasigroup.JointFrameSlot
import Quasigroup.SignedMoveAut
import Quasigroup.SignedQuadratic
import Quasigroup.SignedPerfect

/-! Extend a move by the identity on the omitted space. It preserves the entire pairing and, in the skew case, every split quadratic refinement on the retained coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
  {I : Type v} [Fintype I] [DecidableEq I] {W : Type v} [AddCommGroup W] [Module K W]
  (R : Subgroup Q.Marginal) (b : Q.X ≃ₗ[K] V I K × W)
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

variable {s : Shape K} {i j k : I} (d e : Side) (n : i ≠ j) (x : K)

def motion (s : Shape K) : Q.X ≃ₗ[K] Q.X :=
  (b.trans ((moveAut s d e n x).prodCongr (LinearEquiv.refl K W))).trans b.symm

theorem motion_eq (s : Shape K) (z : Q.X) :
    b (motion b d e n x s z) = (push s d i (atom e j x) (b z).1,(b z).2) :=
  b.apply_symm_apply _

theorem motion_form (s : Shape K) (L : W → W → K) (z w : Q.X) :
    block b s L (motion b d e n x s z) (motion b d e n x s w) = block b s L z w := by
  rw [block,block,motion_eq,motion_eq,form_move _ _ _ n]

def quadratic (u : W → K) (z : Q.X) := singular (b z).1 + u (b z).2

theorem motion_quadratic (sk : s.Skew) (u : W → K) (z : Q.X) :
    quadratic b u (motion b d e n x s z) = quadratic b u z := by
  rw [quadratic,quadratic,motion_eq,singular_move sk _ _ n]

theorem motion_comm (s : Shape K) (f : Side) (ki : k ≠ i) (kj : k ≠ j) :
    ⁅motion b d e ki x s, motion b (opp d) f kj 1 s⁆ =
      motion b e f n (s.σ (x * sign s d)) s := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply LinearEquiv.ext
  intro z
  apply b.injective
  simp only [LinearEquiv.mul_apply,motion_eq]
  exact Prod.ext (DFunLike.congr_fun (Signed.exchange s d e f ki kj n x) (b z).1) rfl

end Frames

end QIso.Tensor.Problem
