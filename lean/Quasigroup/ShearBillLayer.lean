import Quasigroup.ShearBillPass
import Quasigroup.DigitTraceSchedule

/-! Measure exactly the supplied Chinese remainder computation of an arbitrary abelian layer on a board. -/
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

def layer (x : LayerData H N e) (r : PrimePowers x.m d) (b : Board G) (fix : b.Fixed H)
    (limit : b.degree ≤ M) (s : (x.eliminate member ok b fix).next.Answer) :
    Trace s.val ((x.eliminate member ok b fix).restore
      (x.supply pol ok r room b fix limit) s).val (∑ k, r.e k) l := by
  letI := x.den
  letI := x.num
  letI := x.orders
  letI : ∀ i, NeZero (x.m i) := fun i => ⟨(x.positive i).ne'⟩
  letI := x.abelian.comm
  letI := x.abelian.module
  letI := translate H N (X := b.X) fix
  have sz : Nat.card (Additive (Q H N)) ≤ 2^a :=
    (Nat.card_le_card_of_surjective _ (NormalSection.onto H N)).trans
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans room)
  have pos : Nat.card (Row (Additive (Q H N)) b.X (ZMod (∏ i, x.m i))) ≤ M :=
    (Row.total ..).le.trans limit
  let U : Meter ((x.abelian.normalize (X := b.X) fix).rows _) (CRT.read x.m x.coprime)
      (pattern (Additive (Q H N)) (b.code _) b.left)
      (pattern (Additive (Q H N)) (b.code _) b.right) (∑ k, r.e k) :=
    ⟨fun q => Action.CoarseAnswer.scheduled pol ok q sz pos r⟩
  let read : MeterLog U l := by
    intro u L q
    exact DigitTrace.scheduled pol ok q sz pos r guide
  exact pass b (x.abelian.represents (X := b.X) fix) (CRT.system x.m x.coprime)
    (b.code _) ok x.gen x.price U (@read) s

end QIso.ShearBill

