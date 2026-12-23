import Quasigroup.TensorRecursion
import Quasigroup.RestrictedTail

/-! A pointwise fixed subspace of one slot contributes only small
rows below the active tensor. This works even for a nonsplit extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

structure FixedRows where
  E : Submodule (ZMod p) Q.X
  fix : ∀ (g : Q.G) x, x ∈ E → g • x = x

namespace FixedRows
variable {Q} (e : Q.FixedRows)

theorem stable : InvariantUnder Q.G e.E.toAddSubgroup := by
  intro g x h
  rw [e.fix g x h]
  exact h

abbrev D := inducedStep e.E e.stable Q.R
abbrev invariant : InvariantUnder Q.G e.D := induced_stable e.E e.stable Q.R

def active : Problem.{u,v,w} p := by
  letI := above e.E e.stable
  letI := (Q.P.bySpace e.invariant).act
  exact {
    G := Q.G
    X := Q.X ⧸ e.E
    Y := Q.Y
    M := Q.M ⧸ e.D
    R := firstFactor e.E e.stable Q.R Q.P
    P := (Q.P.bySpace e.invariant).descend }

theorem fits (f : Q.Fits m) : e.active.Fits m := by
  refine ⟨?_,f.2⟩
  change finrank (ZMod p) (Q.X ⧸ e.E) ≤ m
  have a := e.E.finrank_quotient_add_finrank
  exact (Nat.le_add_right _ _).trans (a.le.trans f.1)

theorem trivial_on : letI := below e.E e.stable
    ∀ (g : Q.G) (x : e.E), g • x = x := by
  letI := below e.E e.stable
  exact fun g x => Subtype.ext (e.fix g _ x.property)

def tail : Tail e.invariant (finrank (ZMod p) e.E) (Nat.card Q.Y) 1 := by
  letI := below e.E e.stable
  letI := above e.E e.stable
  letI := Section.subAction ((slot Q.Y e.E e.stable).stable Q.R)
  have t := Section.stages_subgroup (⊤ : Subgroup Q.G)
    (((slot Q.Y e.E e.stable).lower Q.R).flag (row_chain e.trivial_on))
  exact ⟨⊤,by simp,_,le_rfl,t⟩

end FixedRows

end QIso.Tensor.Problem
