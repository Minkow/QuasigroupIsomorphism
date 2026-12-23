import Quasigroup.JointFramePolar

/-! Check the two tables on the given generators. The predicate uses no quantifier over the generated matrix group. -/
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

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (S : Twins.Generators R)

def saves (g : R) :=
  (∀ x y, pairingOf O (g.val.val x) (g.val.val y) = pairingOf O x y) ∧
    ∀ x, O.q (g.val.val x) = O.q x

def fixedTest := S.list.all fun g => decide (saves O g)

theorem fixedTest_iff : fixedTest O S = true ↔ Keeps R (pairingOf O) ∧ Fixed R O.q := by
  rw [fixedTest,List.all_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have e (g : R) : saves O g := by
      have a : g ∈ groupOf S.list := by rw [S.generate]; trivial
      induction a using Subgroup.closure_induction with
      | mem g u => exact h g u
      | one => exact ⟨fun _ _ => rfl,fun _ => rfl⟩
      | mul f g _ _ u v =>
        exact ⟨fun x y => (u.1 (g.val.val x) (g.val.val y)).trans (v.1 x y),
          fun x => (u.2 (g.val.val x)).trans (v.2 x)⟩
      | inv g _ u =>
        constructor
        · intro x y
          have w := u.1 (g.val.val.symm x) (g.val.val.symm y)
          rw [g.val.val.apply_symm_apply,g.val.val.apply_symm_apply] at w
          exact w.symm
        intro x
        have w := u.2 (g.val.val.symm x)
        rw [g.val.val.apply_symm_apply] at w
        exact w.symm
    exact ⟨fun g hg => (e ⟨g,hg⟩).1,fun g hg => (e ⟨g,hg⟩).2⟩
  exact fun ⟨a,b⟩ g _ => ⟨a _ g.property,b _ g.property⟩

end Frames

end QIso.Tensor.Problem
