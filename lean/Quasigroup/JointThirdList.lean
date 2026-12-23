import Quasigroup.JointThreeSteps

/-! Exactly three rounds of generator commutators and normal closure suffice. The order bound supplies fuel for each closure, independently of the number of rounds. -/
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

def EnvelopeCriterion : Prop := ∃ A : Q.Anchor, A.ContainsDerived

variable (s : Q.Input)

def thirds := NormalList.down Q.slotTest (Q.singleList s) Q.rounds 3
abbrev thirdGroup := groupOf (Q.thirds s)

theorem thirds_eq : Q.thirdGroup s = Q.series 3 :=
  (NormalList.computes Q.slotTest_iff Q.slotSize (Q.singleList_full s) 3).1

theorem thirds_length : (Q.thirds s).length ≤ Q.rounds :=
  NormalList.short_each Q.slotTest_iff Q.slotSize (Q.singleList_full s) 3

theorem third_normal : (Q.thirdGroup s).Normal := by
  rw [Q.thirds_eq]
  exact derived_normal _ _

variable {Q} (a : Q.Base k) (f : Q.Fits m) (high : 20*m ≤ k) (h : Q.EnvelopeCriterion)

include a f high h in
theorem EnvelopeCriterion.certifies :
    Quasi (Q.thirdGroup s) ∧ (Q.thirdGroup s).index ≤ p^(5*Q.a) := by
  obtain ⟨A,full⟩ := h
  rw [Q.thirds_eq,A.third a f high full]
  exact ⟨A.quasi,A.small⟩

include a f high h in
theorem EnvelopeCriterion.principal : Q.Principal := by
  obtain ⟨A,full⟩ := h
  exact ⟨A,A.controlled a f high full⟩

def EnvelopeCriterion.anchor : Q.Anchor where
  R := Q.thirdGroup s
  normal := Q.third_normal s
  quasi := (h.certifies s a f high).1
  small := (h.certifies s a f high).2

def EnvelopeCriterion.generators : Twins.Generators (h.anchor s a f high).R :=
  ⟨internal (Q.thirds s),internal_all _⟩

theorem EnvelopeCriterion.length : (h.generators s a f high).list.length ≤ Q.rounds := by
  simpa only [generators,internal,List.length_map,List.length_attach] using Q.thirds_length s

include a f high h in
theorem EnvelopeCriterion.recovers (A : Q.Anchor) : Q.thirdGroup s = A.R :=
  congrArg Anchor.R ((h.anchor s a f high).unique A a f high)

end QIso.Tensor.Problem
