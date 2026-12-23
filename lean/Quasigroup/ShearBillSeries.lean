import Quasigroup.ShearBillLayer
import Quasigroup.ShearPlanExtent

/-! Read the tail before the head, exactly as the reverse map consumes solutions. The digit limit is the sum of the actual scheduled exponents. -/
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
open Adic Board NormalSection
variable [Finite G] {H N : Subgroup G} {e a d M c t : ℕ}
    {member : G → List G → Bool} (pol : Policy G a d M)
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) (room : Nat.card G ≤ 2^a)
    (guide : PricedPolicy pol l)
set_option maxHeartbeats 3900000

open FlagShear

def series {H N : Subgroup G} {t : ℕ} :
    (p : Series e H N t) → (r : Series.Schedule d c p) →
    (b : Board G) → (fix : b.Fixed H) → (limit : extent e b ^ (8^t) ≤ M) →
    (s : (p.route member ok b fix).last.Answer) →
      Trace s.val ((p.route member ok b fix).restore
        (ShearPlan.supply pol ok room p r b fix limit) s).val (Series.slots p r) l
  | .stop, _, _, _, _, s => Trace.empty s.val l
  | .step x p, r, b, fix, limit, s =>
    let y := x.eliminate member ok b fix
    let h := ShearPlan.next_room y limit
    let w := ShearPlan.supply pol ok room p r.2 y.next y.fixed h
    let v := (p.route member ok y.next y.fixed).restore w s
    Trace.join (series p r.2 y.next y.fixed h s)
      (layer pol ok room guide x r.1.val b fix ((Nat.le_succ _).trans (ShearPlan.room limit)) v)

end QIso.ShearBill

