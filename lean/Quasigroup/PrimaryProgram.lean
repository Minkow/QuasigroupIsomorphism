import Quasigroup.CoarseRestrict
import Quasigroup.FlagInheritance

/-! A flag on each actual quotient of compatible vectors suffices
for one list of tests. Later tests see the whole surviving coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable {P : Action G I A R}
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k}

open Short Schreier Glue
variable {b c : Pattern I R Z} {u : G} {S : List G}

namespace CoarseAnswer
variable (h : P.CoarseAnswer φ b c u S)


open Gluing

abbrev piece (k : K) := h.live.reduce (φ k)

abbrev down (k : K) := letI := (h.piece k).linearAction
  (h.piece k).descent (φ k ∘ b.times) (h.source k)

def Flag (k : K) (n cap : ℕ) := letI := (h.piece k).linearAction
  letI := (h.down k).act
  Stages (groupOf S) cap (⊥ : AddSubgroup (h.piece k).quotient) ⊤ n

theorem whole [Finite I] [∀ k, Finite (B k)] (k : K) :
    h.Flag k 1 (Nat.card (h.piece k).quotient) := by
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  exact Tensor.Section.oneLayer _ le_rfl

def localGoal (k : K) :=
  (h.piece k).Equation (φ k ∘ b.times) (φ k ∘ P.target b c u)

def program (k : K) {n cap : ℕ} (d : h.Flag k n cap) :=
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  (h.down k).descend.program
    ((h.piece k).goal _ _ (h.goal k)) d

def test (k : K) {n cap : ℕ} (d : h.Flag k n cap) : Schreier.Filter (h.localGoal k) :=
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  (h.program k d).filter.adapt
    ((h.piece k).equation_iff _ _ (h.source k) (h.goal k))

theorem cost (k : K) {n cap : ℕ} (d : h.Flag k n cap) :
    (h.test k d).tests.length = n ∧ ∀ q ∈ (h.test k d).tests, q.bound = cap := by
  letI := (h.piece k).linearAction
  letI := (h.down k).act
  exact ⟨(h.program k d).length,(h.program k d).bound⟩

variable {n price : K → ℕ} (d : ∀ k, h.Flag k (n k) (price k))
    (D : List K) (full : ∀ k, k ∈ D)

def tests : Schreier.Filter (h.live.System b.times (P.target b c u) φ) :=
  Schreier.Filter.compile (p := h.localGoal) (fun k => h.test k (d k)) D full

theorem length :
    (h.tests d D full).tests.length = (D.map n).sum := by
  refine (Schreier.Filter.lengths (p := h.localGoal)
    (fun k => h.test k (d k)) D).trans ?_
  rw [show (fun k => (h.test k (d k)).tests.length) = n from funext fun k => (h.cost k _).1]

end CoarseAnswer
end Action
end QIso.Shifts
