import Quasigroup.JointThreeSteps

/-! Concrete sufficient properties of natural representations. Special linear, special isometry, and the commutator of a quadratic isometry group have separate statements. -/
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
open Invariants
variable (A : Q.Anchor) {K : Type t} [Field K] [Module K Q.X]
   (e : Over K A.R) {D : Type i} [AddCommGroup D] [Module (ZMod p) D]
   {B : Q.X → Q.X → D} {q : Q.X → D}

include e

theorem special_linear (full : ∀ g : Q.Marginal, Special K g → g ∈ A.R) :
    A.ContainsDerived :=
  special_envelope e (fun g _ => full g)

theorem special_isometries (a : Pairing (Q := Q) B) (fix : Keeps A.R B)
    (full : ∀ g : Q.Marginal, Special K g →
      (∀ x y, B (g.val x) (g.val y) = B x y) → g ∈ A.R) : A.ContainsDerived :=
  special_envelope e (fun g h d => full g d (vector_pair h a fix))

def Isometry (K : Type t) [Field K] [Module K Q.X] (q : Q.X → D) (g : Q.Marginal) :=
  (∀ (a : K) (x : Q.X), g.val (a • x) = a • g.val x) ∧
  (∀ x, q (g.val x) = q x)

theorem quadratic_commutators (a : Pairing (polar (Q := Q) q)) (fix : Fixed A.R q)
    (full : ∀ g h : Q.Marginal, Isometry K q g → Isometry K q h → ⁅g,h⁆ ∈ A.R) :
    A.ContainsDerived := by
  have good (g : Q.Marginal) (m : g ∈ envelope A.R) : Isometry K q g :=
    ⟨extension e g m,vector_quad m a fix⟩
  exact commutator_le.mpr fun g m h n => full g h (good g m) (good h n)

end Anchor

end QIso.Tensor.Problem
