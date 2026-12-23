import Quasigroup.JointProjectiveActions

/-! The remaining two-slot input concerns projective natural actions alone. It has no hypothesis about a jointly generated subgroup, a simultaneous lift, or any program. -/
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

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

variable (law : ClassicalLaw.{u,v,w} p m k) (high : 40*m ≤ k)
  (f : Q.Fits m) (a : Q.Base k)

structure Large (R : Subgroup Q.Marginal) : Prop where
  positive : 0 < Q.a
  simple : ¬ Reducible (Q.preimage R) p Q.X
  quasi : Quasi R
  order : p^(35*Q.a) < Nat.card R
  natural : LinearType R ∨ FormType R

def ProjectiveLaw (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Q : Problem.{u,v,w} p) (R : Subgroup Q.Marginal) (S : Subgroup Q.flip.Marginal),
    Large R → Large S → ∀ α : (R ⧸ center R) ≃* (S ⧸ center S),
    Projective (action R) (action S) α ∨ Projective (dualAction p (action R)) (action S) α

include law high f a

theorem large (A : Q.Anchor) : Large A.R := by
  have h : 20*m ≤ k := by omega
  refine ⟨a.pos,A.simple_action a f h,A.quasi,?_,
    or_iff_not_imp_left.mpr (law.for_computed high f a A)⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (show 35*Q.a ≤ k-5*m by have := f.1; omega)) (A.order a f h)

theorem recovered (h : Q.series 3 = R) : Large R ∧ (LinearType R ∨ SelfDual R) := by
  obtain ⟨A,b⟩ := law Q f a
  have s : A.ContainsDerived := b.elim (fun t => t.derived A) (fun t => t.contains A f a high)
  have e := (A.third a f (by omega) s).symm.trans h
  have l : Large R := e ▸ large law high f a A
  exact ⟨l,l.natural.imp_right fun u => self_of_form a.pos l.simple u A e f a high⟩

end NaturalAction

end QIso.Tensor.Problem
