import Quasigroup.JointLight

/-! Apply the sharper potential to the actual quotient and
stabilizer calls, with no lower call after a failed quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Schreier CyclicScan
variable {Q} {s : Q.Input} {k q : ℕ}


abbrev allowance (Q : Problem.{u,v,w} p) := Direct.budget p Q.a Q.b
abbrev Charged (Q : Problem.{u,v,w} p) := ∀ v, Q.P.Counted v Q.allowance

def singleCall (f : ∀ v, Q.P.Solution v) : Q.Charged :=
  fun v => Q.P.single v (Direct.positive (Fact.out : p.Prime).two_le _ _) (f v)

def unswap (r : Q.flip.Charged) : Q.Charged :=
  fun v => (r v).widen (Direct.swap p Q.a Q.b).le

namespace Light
variable (d : Q.Light s)

def visit (up : d.up.Input → d.up.Charged) (down : d.down.Input → d.down.Charged)
    (w : Q.M) : d.toDivision.patch.Counted w (d.up.allowance + d.down.allowance) :=
  d.toDivision.patch.countedSplit w d.toDivision.invariant
    (up ⟨d.cosets.generators,d.cosets.generates⟩ ((QuotientAddGroup.mk' d.toDivision.D) w))
    (fun S h v => down ⟨S,h⟩ v)

def merge (up : d.up.Input → d.up.Charged) (down : d.down.Input → d.down.Charged) :
    Q.Charged := fun v => (d.cosets.combineCalls Q.P v (d.visit up down)).widen d.cost

theorem calls (up : d.up.Input → d.up.Charged) (down : d.down.Input → d.down.Charged)
    (v : Q.M) :
    (d.merge up down v).calls = 1 +
      (d.cosets.reps.map (fun g => (d.visit up down (Q.P.reset g v)).calls)).sum := rfl
end Light

end QIso.Tensor.Problem
