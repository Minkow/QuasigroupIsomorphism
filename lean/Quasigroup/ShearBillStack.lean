import Quasigroup.ShearBillDocket
import Quasigroup.StackRunner

/-! Follow the same finite branch indices as the flag search. A node at fuel zero issues no instruction. -/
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

open Stack
variable {X : Type v} {Y : Type w} {k : ℕ}

def expand (f : X → Search Y) (pay : ∀ x, Docket l k (f x).nodes)
    (root : Docket l k 1) : (c : Instruction X Y) → Docket l k (c.expand f).nodes
  | .stop _ => root
  | .fork _ _ next => root.add
      (Docket.nodes (fun i => (f (next i)).nodes) (fun i => pay (next i)))

def traverse (D : Script X Y) (localFee : X → Docket l k 1) :
    ∀ n x, Docket l k (Stack.run D n x).nodes
  | 0, _ => Docket.empty l k 1
  | n+1, x => expand (Stack.run D n) (traverse D localFee n) (localFee x) (D x)

end QIso.ShearBill

