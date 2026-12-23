import Quasigroup.ShearBillWalk
import Quasigroup.MaskMeterExecution

/-! A batch charges each representative on its own translated target and the shared restricted group. No masks are evaluated on a larger group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open MaskMeter Coupled
variable {F : Type w} {C : Type z} {Y : Type v} {A : Type*}
    [Group F] [Group C] [MulAction G Y] [MulAction F Y] [MulAction C Y]
    [Fintype Y] [DecidableEq Y] (d : Data G F C Y) (m₀ : Methods G C Y A)
    {k : ℕ} (q : Measure m₀ n) (c e : Y → A)
    (read : ∀ S f h, Docket l k (q.apply S f h).2)

def batch (u : G) (S : List G) (x : d.Label) :
    Docket l k (MaskMeter.batch d m₀ q c e u S x).2 := by
  simp only [MaskMeter.batch,List.map_map,Function.comp_def]
  let V := (raw (d.test x) S (d.reps x S)).map d.right
  exact Docket.sum (d.reps x S) _ fun g =>
    read V (d.mask x c) (d.mask x (fun y => e ((u*g) • y)))

def measured (member : G → List G → Bool) (u : G) (S : List G) (U : List Y) :
    Docket l k (MaskMeter.measured d m₀ q c e member u S U).leaves :=
  walk (MaskMeter.batch d m₀ q c e) (batch d m₀ q c e read) member _ u S (d.names U)

end QIso.ShearBill

