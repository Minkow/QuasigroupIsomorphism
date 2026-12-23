import Quasigroup.NaturalDual
import Quasigroup.JointLinearProbe

/-! An accepted linear probe has a compatible slot for the restricted contragredient action, using the very same active subgroup and signed coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Anchor
open Invariants Twins.Natural
variable (A : Q.Anchor)
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

def Active.alsoDual (D : A.Active m c) :=
  Nonempty (Twins.Slot D.data (Twins.dualAction p
    (Q.Marginal.subtype.comp (A.R.subtype.comp D.U.subtype))))

variable {K : Type v} [Field K] [Module K Q.X] [Finite K] [Module (ZMod p) K]
  [CharP K p] (e : Over K A.R)
  {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

theorem linearDual (d : Full (e.matrices b)) (many : 15 ≤ Fintype.card I) (f : Q.Fits m) :
    (A.linearActive (c := c) e b d many f).alsoDual := by
  have bound := (half_eq b).le.trans f.1
  refine ⟨onDual (A.naturalRep e b) (A.natural_faithful e b)
    (A.natural_full e b d) many bound _ b.symm.toAddEquiv ?_⟩
  intro g v
  change b.symm (e.matrices b g.val *ᵥ v) = g.val.val.val (b.symm v)
  rw [e.law,b.symm_apply_apply]

theorem probeDual (x : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k) (r : A.Ready m k)
    (S : Twins.Generators A.R) (yes : (A.probe (c := c) x f high r S).test = true) :
    ((A.probe (c := c) x f high r S).recover yes).alsoDual := by
  unfold probe
  dsimp only
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  letI : CharP (commuting A.R) p := characteristic (R := A.R) x.pos
  apply linearDual

end Anchor

end QIso.Tensor.Problem
