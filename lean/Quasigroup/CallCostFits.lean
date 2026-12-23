import Quasigroup.CallCostDown
import Quasigroup.CallCostSeries

/-! Transfer a sharper charge through subgroup restriction and transport of actions. All bounds quantify over the actual source list, patch and target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

def Fits (f : Task G M b) (k : ℕ) : Prop :=
  ∀ S P w, (f S P w).2.val ≤ k

theorem restrict_bound {f : Task G M b} {k : ℕ} (h : Fits f k) (H : Subgroup G) :
    Fits (restrictTo H f) k :=
  fun S P w => h _ (AxisSteps.relay H S P) w

omit [DistribMulAction G M] in
theorem transport (i j : DistribMulAction G M) (e : i = j)
    (f : @Task G _ _ M _ j b) (h : @Fits G _ _ M _ j b f c) :
    @Fits G _ _ M _ i b ((congrArg (fun t => @Task G _ _ M _ t b) e).mpr f) c := by
  subst j
  exact h

variable (H : Subgroup G) {D E : AddSubgroup M} (k : InvariantUnder G D) (l : InvariantUnder G E)
    (s : InvariantUnder H D) (t : InvariantUnder H E)

theorem down_bound (f : letI := Section.layerAct k l; Task G (Section.Layer D E) b)
    (h : letI := Section.layerAct k l; Fits f c) :
    letI := Section.layerAct s t
    Fits (down H k l s t f) c := by
  letI := Section.layerAct k l
  exact transport _ _ (AxisSteps.natural H k l s t) (restrictTo H f) (restrict_bound h H)

theorem bill_le (r : Result A n) (f : At A B b) (h : ∀ u S r, (f u S r).2.val ≤ c) :
    (bill r f).sum ≤ c := by
  rcases r with ⟨_|⟨u,S⟩,ok,sz,z,a,full⟩
  · exact Nat.zero_le _
  simp only [bill,List.sum_cons,List.sum_nil,Nat.add_zero]
  apply h

end QIso.CallCost

