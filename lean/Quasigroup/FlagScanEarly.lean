import Quasigroup.FlagScanBuild
import Quasigroup.FlagScanFaithful
import Quasigroup.CutBoundaries

/-! If every irreducible quotient has dimension at most l, each individual action kernel admits a single allowed step. Their intersection is enough, even when the simultaneous image has order above the cutoff. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


namespace Deck
variable (A : Deck V)
omit [DistribMulAction G V] in
theorem index (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (φ : G →* AddAut V) :
    φ.ker.index ≤ p^(A.vectors.length^2) := by
  letI := A.present
  rw [Subgroup.index_ker]
  let code := fun g : φ.range => fun i => g.val (A.basis p i)
  have inj : Function.Injective code := by
    intro g k r
    have e : g.val.toAddMonoidHom.toZModLinearMap p = k.val.toAddMonoidHom.toZModLinearMap p :=
      (A.basis p).ext (congrFun r)
    exact Subtype.ext (AddEquiv.ext fun x => DFunLike.congr_fun e x)
  have t := Nat.card_le_card_of_injective code inj
  rw [Nat.card_fun,Nat.card_fin,A.order p,←pow_mul,←sq] at t
  exact t
end Deck

namespace Equipped
variable (E : Equipped p G V) {l : ℕ}

def narrow (l : ℕ) : Bool :=
  E.order.entries.all fun i => decide ((E.layer i).vectors.length ≤ l)

theorem early [Finite G] (f : Function.Injective (SmallSlot.action G V))
    (h : E.narrow l = true) : domain p l G = E.flag.changeGroup.ker := by
  rw [domain,←E.flag.kernel_eq f,sup_eq_right]
  intro g t
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  funext i
  have s := of_decide_eq_true (List.all_eq_true.mp h i (E.order.all i))
  let φ := (E.flag.A i).view
  have card : φ.ker.index ≤ p^(l^2) :=
    ((E.layer i).index p φ).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.pow_le_pow_left s 2))
  exact MonoidHom.mem_ker.mp ((Cut.Peel.normal_step inferInstance card).contains t)

end Equipped
end QIso.FlagScan

