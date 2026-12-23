import Quasigroup.LayerBillDigit
import Quasigroup.CallCostDown

/-! Changing the action along a proved equality and restricting the input subgroup preserve both counters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1830000

def restrictFee {f : Task G M b} {k : ℕ} (h : Detail f k) (H : Subgroup G) :
    Detail (restrictTo H f) k :=
  fun S P w => h _ (AxisSteps.relay H S P) w

def carry (i j : DistribMulAction G M) (e : i = j)
    (f : @Task G _ _ M _ j b) (h : @Detail G _ _ M _ j b f c) :
    @Detail G _ _ M _ i b ((congrArg (fun t => @Task G _ _ M _ t b) e).mpr f) c := by
  subst j
  exact h

variable (H : Subgroup G) {D E : AddSubgroup M} (k : InvariantUnder G D) (l : InvariantUnder G E)
    (s : InvariantUnder H D) (t : InvariantUnder H E)

def downFee (f : letI := Section.layerAct k l; Task G (Section.Layer D E) b)
    (h : letI := Section.layerAct k l; Detail f c) :
    letI := Section.layerAct s t
    Detail (down H k l s t f) c := by
  letI := Section.layerAct k l
  exact carry _ _ (AxisSteps.natural H k l s t) (restrictTo H f) (restrictFee h H)


end QIso.LayerBill

