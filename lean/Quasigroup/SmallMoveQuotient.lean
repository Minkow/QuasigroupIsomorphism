import Quasigroup.FinestApply
import Quasigroup.FinestCore
import Quasigroup.PrimeCutsOrder
import Quasigroup.PrimeCutsBase

/-! Read the semisimple image on the direct sum of the actual flag quotients. This supplies a faithful action of precisely the original prime-field dimension, also for the empty flag. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Module Subgroup Tensor Tensor.Problem Clifford Finest Short
universe u
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable {I : Type u} (B : I → Constituent G p)

theorem system_points [Finite G] (faith : Faithful B) (t : Labels B) (w : G) :
    (system B faith).act w t = t ↔ w ∈ (system B faith).stab t := by
  rcases t with ⟨i,j⟩
  change (@Sigma.mk I (fun i => (B i).layout.I) i ((B i).layout.perm w j)) =
    (@Sigma.mk I (fun i => (B i).layout.I) i j) ↔ (B i).layout.perm w j = j
  exact (show Function.Injective (@Sigma.mk I (fun i => (B i).layout.I) i)
    from sigma_mk_injective).eq_iff

theorem diagonal_faith (faith : Faithful B) :
    Function.Injective (SmallSlot.action G (∀ i, (B i).V)) := by
  intro g h k
  apply faith
  intro i x
  let y : ∀ j, (B j).V := Pi.single i x
  have r : g • y i = h • y i := congrFun (DFunLike.congr_fun k y) i
  simpa only [y, Pi.single_eq_same] using r

def quotient (S : Series p G V) : PrimeCuts.Input G where
  p := p
  X := S.W
  view := S.changeGroup
  onto := S.full
  V := ∀ i, (S.piece i).V
  faithful := diagonal_faith _ S.joint_faith

theorem quotient_dim (S : Series p G V) :
    (quotient S).d = finrank (ZMod p) V := by
  change finrank (ZMod p) (∀ i, (S.piece i).V) = _
  rw [finrank_pi_fintype]
  exact S.dimension

end QIso.SmallMove

