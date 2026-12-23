import Quasigroup.FibreRefine
import Quasigroup.Extensions

/-! The contraction lemma of §6, without a global group on the letters. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.FibreChart
open Law
variable {Ω G I J : Type*} [AddCommGroup G] (C : FibreChart Ω G I J)

def supportDiff (A : AddSubgroup G) : Set G :=
  {g | ∃ a b : Ω, C.label a = C.label b ∧ C.value a - C.value b = g ∧ g ∈ A}

def span (A : AddSubgroup G) := AddSubgroup.closure (C.supportDiff A)

theorem span_le (A : AddSubgroup G) : C.span A ≤ A := by
  apply (AddSubgroup.closure_le _).mpr
  rintro g ⟨a,b,_,_,hg⟩
  exact hg

theorem span_fine (A : AddSubgroup G) (a b : Ω) :
    fine (C.span A) C.label C.value a = fine (C.span A) C.label C.value b ↔
      fine A C.label C.value a = fine A C.label C.value b := by
  simp only [fine,Prod.mk.injEq,quotient_eq]
  refine ⟨fun h => ⟨C.span_le A h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  exact AddSubgroup.subset_closure (show C.value a-C.value b ∈ C.supportDiff A from
    ⟨a,b,h.2,rfl,h.1⟩)

variable [Fintype Ω] [Fintype G] (μ : Law Ω)

theorem generated (A : AddSubgroup G) (opt : ∀ D, C.score μ A ≤ C.score μ D) :
    C.span A = A := by
  have he : μ.joint (quotient (C.span A) C.value) C.label =
      μ.joint (quotient A C.value) C.label := μ.change (C.span_fine A)
  have h := opt (C.span A)
  unfold score Law.cond at h
  rw [he] at h
  rcases (C.span_le A).eq_or_lt with h' | h'
  · exact h'
  · linarith [bits_strict h']

def projected (A : AddSubgroup G) :=
  (μ.prod μ).cond (quotient A C.total) C.target - μ.cond (quotient A C.value) C.label

omit [Fintype G] in
theorem decrease (A : AddSubgroup G) : C.projected μ A ≤ C.drop μ := by
  have h := (C.refine A).drop_nonneg μ
  rw [C.refine_drop A μ] at h
  exact sub_nonneg.mp h

variable {P : ℕ} [NeZero P]

theorem contract (hP : ∀ x : G, P • x = 0)
    (L : ℕ) (hLp : 0 < L) (hL : P ≤ 2^L)
    (n : ℝ) (hn : 1 ≤ n) (hs : Real.logb 2 (Fintype.card G) ≤ n)
    (A : AddSubgroup G) (opt : ∀ D, C.score μ A ≤ C.score μ D) :
    C.span A = A ∧
    bits (⊤ : AddSubgroup G) - bits A ≤ 2*C.loss μ ⊤ ∧
    C.loss μ A ≤ 1026*((L:ℝ) + Real.logb 2 (n+2))*(C.drop μ - C.projected μ A) := by
  refine ⟨C.generated μ A opt,C.index_bound μ A (opt ⊤),?_⟩
  have hPA : ∀ x : A, P • x = 0 := fun x => Subtype.ext (hP x.val)
  have hsA : Real.logb 2 (Fintype.card A) ≤ n := by
    refine le_trans (Real.logb_le_logb_of_le (by norm_num) (by positivity) ?_) hs
    exact Nat.cast_le.mpr (Fintype.card_le_of_injective _ A.subtype_injective)
  have h := (C.refine A).contract_top μ hPA L hLp hL n hn hsA (C.refine_best A μ opt)
  rw [C.refine_loss A μ,C.refine_drop A μ] at h
  exact h

theorem minimizer : ∃ A, ∀ D, C.score μ A ≤ C.score μ D := by
  obtain ⟨A,_,hA⟩ := exists_min_image univ (C.score μ) univ_nonempty
  exact ⟨A,fun D => hA D (mem_univ D)⟩

end QIso.Entropy.FibreChart
