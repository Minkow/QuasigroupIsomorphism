import Quasigroup.JointStableGroup
import Quasigroup.JointUnique

/-! Existence suffices as a proposition. The returned group's carrier is computed by sifting and deriving the input list, with no selection from existential witnesses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

def Principal : Prop := ∃ A : Q.Anchor, A.Controls

variable {Q} (s : Q.Input) (a : Q.Principal)

include a in
theorem Principal.certified :
    Quasi (Q.stableGroup s) ∧ (Q.stableGroup s).index ≤ p^(5*Q.a) := by
  obtain ⟨A,c⟩ := a
  rw [A.exact s c]
  exact ⟨A.quasi,A.small⟩

def Principal.anchor : Q.Anchor where
  R := Q.stableGroup s
  normal := Q.stable_normal s
  quasi := (a.certified s).1
  small := (a.certified s).2

def Principal.generators : Twins.Generators (a.anchor s).R := Q.stableGen s

theorem Principal.short : (a.generators s).list.length ≤ Q.rounds :=
  Q.stableGen_size s

theorem Principal.controls : (a.anchor s).Controls := fun _ => Q.stable_greatest s

include a in
theorem Principal.identifies (A : Q.Anchor) (b : Q.Base k)
    (f : Q.Fits m) (high : 20*m ≤ k) :
    groupOf (Q.stableList s) = A.R :=
  congrArg Anchor.R ((a.anchor s).unique A b f high)

end QIso.Tensor.Problem
