import Quasigroup.JointFullIff
import Quasigroup.JointLinearActive

/-! A Boolean criterion over the intrinsic field, with construction from a successful test. Both results use the same coordinates. -/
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

structure LinearProbe (m c : ℕ) where
  test : Bool
  correct : test = true ↔ LinearType A.R
  recover : test = true → A.Active m c
  entire : ∀ h, (recover h).U = ⊤

variable (x : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k) (r : A.Ready m k)
  (S : Twins.Generators A.R)

def probe : A.LinearProbe m c := by
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  letI : CharP (commuting A.R) p := characteristic (R := A.R) x.pos
  letI : FiniteDimensional (ZMod p) (commuting A.R) := Module.Finite.of_finite
  let e := intrinsic x.pos r.simple
  let d := Invariants.coordinates (commuting A.R) Q.X
  have t := enough e f high r.large
  have many : 15 ≤ Fintype.card (Index (commuting A.R) Q.X) :=
    by rw [card_index]; exact t
  let o : Index (commuting A.R) Q.X := ⟨⟨0,by omega⟩⟩
  have h := star_iff e d S o
  exact ⟨starTest e d S o,h.trans ⟨e.implies d,fun z =>
    z.full x.pos r.simple f high r.large d⟩,
    fun b => A.linearActive e d (h.mp b) many f,fun _ => rfl⟩

end Anchor

end QIso.Tensor.Problem
