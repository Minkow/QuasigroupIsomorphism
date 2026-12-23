import Quasigroup.ShearBillTicket

/-! For each representative record its inner shear corrections before its outer reverse pass, then move to the next representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open Carry Wiring Tensor.Problem FlagScan PrimeCuts
open TerminalScan Shifts Short VectorModel Separation VectorChain PositionScan
universe u v
variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    {c d z L B H h a b : ℕ} {T : Stage G}
    (R : SmallMove.Room c L d z) (facts : ClassicalFacts.{u,u,u} c)
    (P : Parameters c d z L B) (cap : L^2 ≤ B)
    (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 295000
set_option synthInstance.maxSize 16700
open ShearPlan
variable (win : Space d z L B (scale L H))
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 365000

open DigitTrace

def joined {I : Type*} {l : Prices} {f g : I → ℕ}
    (a : ∀ i, Log (f i) l) (v : ∀ i, Log (g i) l) :
    (xs : List I) → Log ((xs.map f).sum + (xs.map g).sum) l
  | [] => Log.empty _
  | i::xs =>
    ((a i).append (v i) |>.append (joined a v xs)).cast (Nat.add_add_add_comm ..)

variable (i : Instance c d z L B H Z U T)
    (pol : Instance.Prime Z d z L B H T) (guide : PricedPolicy pol (prices d z L))

def replay :
    Log (digits R facts cap large i + (i.inspect (data R facts cap large i) pol).digits)
      (prices d z L) := by
  let v := data R facts cap large i
  let y := terminals i.deg i.base (by positivity) i.ac T i.chart i.limit v
  let w := LiftMeter.traces i.deg i.base (by positivity) i.ac.toReady T i.mass pol y
  let m := joined (f := fun g => (item R facts cap large i g).used)
    (g := fun g => (w g).calls) (fun g => (item R facts cap large i g).log)
    (DigitTrace.used i.deg i.base (by positivity) i.ac.toReady T i.mass pol y guide)
    Z.cut.lists.1
  refine m.cast (congrArg (digits R facts cap large i + ·) ?_)
  refine Eq.trans ?_ (digits_eq i.deg i.base (by positivity) i.ac T i.chart i.limit v i.mass pol).symm
  simp only [PositionScan.outcome,LiftMeter.outcome,LiftMeter.rows,List.map_map]
  rfl

end QIso.ShearBill

