import Quasigroup.SparseFibres

/-! Use all centers as graphs. The next prefix is exactly the set of inputs with a missed output, so no ordering of centers or auxiliary test enters its definition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B] [Fintype B]
  (R : A → Finset B)
variable (M : Finset (A →+ B)) (τ : ℝ)
variable {K : Type w} [Field K] [Fintype K] [Module K B] {I : Type t} [Fintype I]
  [DecidableEq I] (S : Scale (A × B)) {γ κ D : ℝ}

variable (L : ℝ)

def pending (x : A) := ∃ y ∈ R x, ∀ U ∈ M, U x ≠ y

omit [Fintype A] [Fintype B] in
theorem partition {x : A} {y : B} (v : y ∈ R x) :
    pending R M x ∨ ∃ U ∈ M, U x = y := by
  by_cases e : ∀ U ∈ M, U x ≠ y
  · exact Or.inl ⟨y,v,e⟩
  push_neg at e
  exact Or.inr e

theorem why (x : A) (v : pending R M x) :
    large R L x ∨ missed (trimmed R L) M τ x := by
  by_cases e : large R L x
  · exact Or.inl e
  right
  obtain ⟨y,w,a⟩ := v
  intro h
  have b : y ∈ trimmed R L x := by rwa [trimmed,if_neg e]
  obtain ⟨U,u,j⟩ := h _ b
  exact a U (mem_filter.mp u).1 j

variable (w : 0 ≤ L) (h : Dichotomy R L)
  (d : Conditions (K := K) (I := I) S (trimmed R L) M τ γ)

include w h d in
theorem residual_bound (c : clean (trimmed R L) M τ) :
    density (pending R M) < L*density (raw R) + γ :=
  lt_of_le_of_lt (either_bound (why R M τ L))
    (add_lt_add_of_le_of_lt (oversized R L w h) (uncovered _ _ _ _ d c))

include w h d in
theorem next_step :
    (num (values (trimmed R L) M τ) ≤ num M * (L/τ) ∧
      ∃ b ∈ values (trimmed R L) M τ, b ≠ 0) ∨
    density (pending R M) < L*density (raw R) + γ := by
  rcases alternative _ _ _ _ d (trimmed_thin R L w) with a|⟨c,_⟩
  · exact Or.inl a
  exact Or.inr (residual_bound R M τ S L w h d c)

end QIso.Sparse

