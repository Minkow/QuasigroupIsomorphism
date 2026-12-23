import Quasigroup.ShearPlanRoute
import Quasigroup.FlagRunExecute

/-! Populate all terminal flag calls by a policy. Calls that split need no reverse pass. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts FlagRun FlagShear Adic
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] [Fintype I]
    {p : Limits} {s : View A} {c e : X → Z} {a d M : ℕ}
set_option maxHeartbeats 1500000

structure Kit (A : I → Axis.{u}) [Fintype I] (p : Limits) (a d M : ℕ) where
  policy : ∀ s : View A, Policy s.flags.stabilizer a d M
  small : ∀ s : View A, Nat.card s.flags.stabilizer ≤ 2^a
  modulus : p.n ≤ d
  positions : 2^p.cap ≤ M

namespace Kit
variable (K : Kit A p a d M)

def restore (q : Call s c e p) : q.stage.route.need :=
  reverse s.flags.filtered q.ready.square q.ready.multiple (s.board c e)
    s.flags.onto s.flags.first (K.policy s) (K.small s) K.modulus q.ready.base
      (budget q.ready.input (q.ready.span q.normal) K.positions)

def solve : (v : Task s c e p) → v.Need
  | .normalize .. | .again .. => PUnit.unit
  | .done q _ => K.restore q

def supply (P : Plan A c e p) : P.Data := fun s => K.solve (P s)

end Kit

end QIso.ShearPlan

