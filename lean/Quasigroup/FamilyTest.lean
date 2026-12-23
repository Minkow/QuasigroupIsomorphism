import Quasigroup.ConjugateTest

/-! From one-slot tests at sufficient density to the identity of
operators on the projected residual module. Each test can choose
its own probability space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Module Active
universe u v w t s
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a h : ℕ}
    {p : ℕ} [Fact p.Prime] {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : V.Names → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : V.Equations a (ZMod p) E}
    (U : Laws N L) (S : Slots N p)

def act (g : G) : Lift L where
  map := N.action p g
  p := S.back g
  q := U.back g
  single := S.single g
  ok := U.compatible g

variable [DecidableEq α] [Subsingleton (E V.zero)]

theorem one_test (g f t : G) (r : Retained L) {A : Finset V.Names} (live : A ⊆ V.active)
    (large : Fintype.card α ≤ 2^h * (V.points A).card) (enough : h+3 ≤ a)
    (test : ∀ i ∈ A, S.test g f t i) :
    ∀ y ∈ Laws.Clear L a, (Laws.Image L).mkQ (U.delta g f t y) = 0 := by
  intro y hy
  refine residual (act U S g) (act U S f) (act U S t) r live large enough ?_ hy
  intro x i hi
  rcases mem_insert.mp hi with e|e
  · subst i; exact Subsingleton.elim _ _
  exact S.local_test (test i e) x

variable {Ω : Type w} [Fintype Ω] [Nonempty Ω]

def success (c : Ω → G) (g f t : G) (ω : Ω) (i : V.Names) :=
  S.test (c ω*g*(c ω)⁻¹) (c ω*f*(c ω)⁻¹) (c ω*t*(c ω)⁻¹) i

def rate (h : ℕ) (c : Ω → G) (g f t : G) :=
  ∀ i ∈ V.active, Fintype.card Ω ≤ 2^h * (univ.filter fun ω => success S c g f t ω i).card

theorem aggregate (g f t : G) (r : Retained L) (c : Ω → G) (enough : h+3 ≤ a)
    (probability : rate S h c g f t) :
    ∀ y ∈ Laws.Clear L a, (Laws.Image L).mkQ (U.delta g f t y) = 0 := by
  obtain ⟨ω,mass⟩ := V.choice _ probability
  exact U.descend_test S (c ω) g f t
    (one_test U S _ _ _ r (V.sufficient _ _) mass enough (fun _ hi => (mem_filter.mp hi).2))

theorem vanishes (b₁ b₂ b₃ : U.answer S a) (r : Retained L)
    (c : Ω → G) (enough : h+3 ≤ a)
    (probability : rate S h c (U.choose S a b₁) (U.choose S a b₂) (U.choose S a b₃)) :
    (U.representation S a b₁ - 1) * (U.representation S a b₂ - 1) *
      (U.representation S a b₃ - 1) = 0 :=
  U.triple S a _ _ _ (aggregate U S _ _ _ r c enough probability)

end QIso.Glue.Family
