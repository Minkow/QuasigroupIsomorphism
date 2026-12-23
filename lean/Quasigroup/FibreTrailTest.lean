import Quasigroup.FibreTrailResidual
import Quasigroup.SupportTest

/-! Transfer the ternary support estimate to the actual residual representation. Point density is measured before choosing one common conjugation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family Glue.Active
universe u v w t s
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h d : ℕ}
    {p : ℕ} [Fact p.Prime] {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : V.Names → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : V.Equations a (ZMod p) E}
    (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 17000

variable [DecidableEq α] [Subsingleton (E V.zero)]

theorem local_zero (g f t : G) (r : Retained L) {A : Finset V.Names}
    (large : Fintype.card α ≤ 2^h * (V.points A).card) (size : 3 ≤ a) (room : a*(2*h+1) ≤ d)
    (test : ∀ i ∈ A, S.test g f t i) :
    ∀ y ∈ Laws.Clear L d, (Laws.Image L).mkQ (U.delta g f t y) = 0 := by
  intro y hy
  refine residual (act U S g) (act U S f) (act U S t) r size large room ?_ hy
  intro x i hi
  rcases mem_insert.mp hi with e|e
  · subst i; exact Subsingleton.elim _ _
  exact S.local_test (test i e) x

variable {Ω : Type w} [Fintype Ω] [Nonempty Ω]

theorem aggregate (g f t : G) (r : Retained L) (c : Ω → G) (size : 3 ≤ a)
    (room : a*(2*h+1) ≤ d) (probability : Family.rate S h c g f t) :
    ∀ y ∈ Laws.Clear L d, (Laws.Image L).mkQ (U.delta g f t y) = 0 := by
  obtain ⟨ω,mass⟩ := V.choice _ probability
  exact U.descend_test S (c ω) g f t
    (local_zero U S _ _ _ r mass size room (fun _ hi => (mem_filter.mp hi).2))

theorem vanishes (b₁ b₂ b₃ : U.answer S d) (r : Retained L)
    (c : Ω → G) (size : 3 ≤ a) (room : a*(2*h+1) ≤ d)
    (probability : Family.rate S h c (U.choose S d b₁) (U.choose S d b₂) (U.choose S d b₃)) :
    (U.representation S d b₁ - 1) * (U.representation S d b₂ - 1) *
      (U.representation S d b₃ - 1) = 0 :=
  U.triple S d _ _ _ (aggregate U S _ _ _ r c size room probability)

end QIso.FibreTrail

