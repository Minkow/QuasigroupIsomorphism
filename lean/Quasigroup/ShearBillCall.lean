import Quasigroup.ShearBillRoute
import Quasigroup.ShearPlanTask

/-! Price the actual correction after lifting the computed diagonal transporter. The number of available digits uses the current height. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open Carry Wiring Shifts FlagRun FlagShear Adic
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] [Fintype I]
    {p : Limits} {s : View A} {c e : X → Z} {a d M : ℕ}
set_option maxHeartbeats 1500000
open DigitTrace ShearPlan
variable {l : Prices} (K : Kit A p a d M)
    (price : ∀ s : View A, PricedPolicy (K.policy s) l)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500
set_option maxHeartbeats 4200000

def count (s : View A) (p : Limits) :=
  Nat.clog 2 (FlagBudget.height s.flags.record) * Fintype.card (Primes p.n)

def pull (q : Call s c e p) (v : q.stage.Direct p.T p.d p.a p.η) :
    q.stage.route.last.Answer :=
  ⟨_,FlagShear.last s.flags.diagonal q.stage.onto q.stage.K q.stage.exact
    q.stage.route.last q.stage.route.fixed v.exact⟩

def terminal (q : Call s c e p) (v : q.stage.Direct p.T p.d p.a p.η) :
    Trace (pull q v).val (q.stage.answer v (K.restore q)) (count s p) l :=
  route s.flags.filtered q.ready.square q.ready.multiple (s.board c e)
    s.flags.onto s.flags.first (K.policy s) (K.small s) K.modulus q.ready.base
      (ShearPlan.budget q.ready.input (q.ready.span q.normal) K.positions) (price s)
      (pull q v)

end QIso.ShearBill

