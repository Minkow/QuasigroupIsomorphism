import Quasigroup.PrimaryProgram
import Quasigroup.CoarseReturn

/-! Run a sequence of quotient tests, correct the list and restore
the outer representative. Cost parameters for different primes may differ. -/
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


variable (tests : Schreier.Filter (h.live.System b.times (P.target b c u) φ))
    (member : G → List G → Bool) (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)

def filtered : State (groupOf S) :=
  run (subMember member) (start (select (subMember member) (internal S))) tests.tests

include ok in
theorem system_correct :
    (reply (h.filtered tests member)).Correct (h.live.System b.times (P.target b c u) φ) := by
  have good := Sims.member_subtype ok (groupOf S)
  exact tests.answer good ((Short.generates good (internal S)).trans (internal_all S))

include ok in
theorem small [Finite G] : compressed (h.filtered tests member) :=
  let good := Sims.member_subtype ok (groupOf S)
  run_compressed good (a := start (select (subMember member) (internal S)))
    (Schreier.trim good _) _

variable {N : Subgroup G} (d : P.Layer N) [DecidableEq R]
  (L : List b.Open) (cap : ℕ) (T : List N)

def execute := h.back d L cap T member (h.filtered tests member)

include ok

theorem exec_size [Finite G] {x : G} {U : List G}
    (e : h.execute tests member d L cap T = some (x,U)) :
    2^U.length ≤ Nat.card (groupOf S) * Nat.card (N.subgroupOf (groupOf S)) :=
  h.back_size d L cap T member _ ok (h.small tests member ok) e

theorem execute_correct [N.Normal] [Finite R] [Fintype K] (split : Split φ)
    (gen : groupOf T = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap) :
    (reply (h.execute tests member d L cap T)).Correct (P.Exact b c) :=
  h.recovered d L cap T member _ ok split gen all bound (h.system_correct tests member ok)

def reference [Finite I] [∀ k, Finite (B k)] (D : List K) (full : ∀ k, k ∈ D) :=
  h.tests h.whole D full

end CoarseAnswer
end Action
end QIso.Shifts
