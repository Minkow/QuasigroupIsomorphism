import Quasigroup.SparseBound

/-! The sparse alternative with explicit numerical hypotheses. The exceptional output is an element of a short, intrinsically defined list. -/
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

structure Conditions (S : Scale (A × B)) (R : A → Finset B) (M : Finset (A →+ B)) (τ γ : ℝ) : Prop where
  kill : Squarefree S.m
  positive : 0 < γ
  threshold : 0 < τ
  rank : GridRank R K I
  centers : ∃ κ D : ℝ, Listed R M κ D ∧ D*τ < κ ∧
    lossFactor S (gridValue K I γ)*κ ≤ γ

def missed (x : A) := ¬covered R M τ x
variable (a : Conditions (K := K) (I := I) S R M τ γ)

include a in
theorem uncovered (v : clean R M τ) :
    density (missed R M τ) < γ := by
  have j : missed R M τ = occupied (residual R M τ) :=
    funext fun x => propext (same_points R M τ v x)
  rw [j]
  obtain ⟨κ,D,w,g,h⟩ := a.centers
  exact sparse R M τ S a.kill a.positive h a.rank w a.threshold.le g

include a in
theorem alternative {W : ℝ} (j : thin R W) :
    (num (values R M τ) ≤ num M * (W/τ) ∧ ∃ b ∈ values R M τ, b ≠ 0) ∨
    (clean R M τ ∧ keep R M τ ⊆ M ∧ density (missed R M τ) < γ) := by
  by_cases e : clean R M τ
  · exact Or.inr ⟨e,filter_subset _ _,uncovered R M τ S a e⟩
  unfold clean at e
  push_neg at e
  exact Or.inl ⟨budget R M τ a.threshold j,e⟩

end QIso.Sparse

