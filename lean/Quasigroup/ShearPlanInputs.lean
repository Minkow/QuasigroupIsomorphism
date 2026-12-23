import Quasigroup.ShearPlanRows
import Quasigroup.PrimeCutsPrices

/-! The grouped representation has the exact original volume and trivial common kernel, including when the family is empty. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring PrimeCuts
universe u v w z
variable {I : Type u} (A : I → Axis.{u}) [Fintype I]
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 12000
set_option maxHeartbeats 1600000

def inputs (j : Keys A) : Input (Changes A) := by
  letI hf : Fact (char A j).Prime := ⟨prime A j⟩
  letI hm : Module (ZMod (char A j)) (Row A j) := AddCommGroup.zmodModule (exp A j)
  letI hd : FiniteDimensional (ZMod (char A j)) (Row A j) := Module.Finite.of_finite
  exact @fromAction _ _ (char A j) hf (Row A j) _ hm hd (action A j)

theorem separated : Function.Injective (fun j => (inputs A j).p) := distinct A

theorem volume_eq : volume (inputs A) = Nat.card (Tuple A) := by
  rw [Nat.card_congr (pack A),Nat.card_pi]
  exact Finset.prod_congr rfl fun j _ => (Input.size (inputs A j)).symm

theorem trivial : start (inputs A) = ⊥ := by
  apply bot_unique
  intro g hg
  change g ∈ ⨅ j, (inputs A j).view.ker at hg
  rw [Subgroup.mem_iInf] at hg
  apply Subgroup.mem_bot.mpr
  funext i
  apply AddEquiv.ext
  intro x
  let j := key A i
  let k : {i // key A i = j} := ⟨i,rfl⟩
  have e : (action A j).rangeRestrict g = 1 := MonoidHom.mem_ker.mp (hg j)
  have y : action A j g = 1 :=
    congrArg (fun u : (action A j).range => u.val) e
  let v : Row A j := Pi.single k x
  have t : g i (v k) = v k := congrFun (DFunLike.congr_fun y v) k
  rw [show v k = x from Pi.single_eq_same _ _] at t
  exact t

theorem soluble : IsSolvable (start (inputs A)) := by
  rw [trivial]
  infer_instance

end QIso.ShearPlan

