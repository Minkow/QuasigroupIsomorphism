import Quasigroup.SparseNearby

/-! Dependence of all outputs is a property of the original relation. A single-valued selection of the remainder is used only to prove the density estimate. -/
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

def GridRank (K I : Type*) [Field K] [Module K B] [Fintype I] :=
  ∀ W : Board I A, ∃ V : Submodule K B, Module.finrank K V < Fintype.card I^2 ∧
    ∀ i : I × I, ∀ y ∈ R (atCell W i), y ∈ V

omit [Fintype A] [Fintype K] [DecidableEq I] in
theorem passed (h : GridRank R K I) {P : A → Prop} {f : A → B}
    (j : ∀ x, P x → f x ∈ R x) : Dependent f P K I := by
  apply Energy.rank
  intro W u
  obtain ⟨V,c,v⟩ := h W
  exact ⟨V,c,fun i => v i _ (j _ (u i.1 i.2))⟩

theorem sparse (a : Squarefree S.m) (p : 0 < γ)
    (slack : lossFactor S (gridValue K I γ)*κ ≤ γ) (h : GridRank R K I)
    (w : Listed R M κ D) (q : 0 ≤ τ) (gap : D*τ < κ) :
    density (occupied (residual R M τ)) < γ := by
  by_contra! t
  let T := residual R M τ
  obtain ⟨f,v⟩ := pick T
  have u := passed R h (f := f) (P := occupied T)
    (fun x e => inc R M τ x (v x e))
  obtain ⟨L,b,r⟩ := partial_agreement S f _ a p t u
  have y := le_of_mul_le_mul_left (slack.trans r) (loss_pos S (value_pos K I p))
  have l := mul_le_mul_of_nonneg_right y (Nat.cast_nonneg (Fintype.card A))
  rw [← hits_eq] at l
  exact (misses R M τ L b w q gap).not_ge
    (l.trans (freq_on _ _ (table_subset T v) _))

def covered (x : A) := ∀ y ∈ R x, ∃ L ∈ keep R M τ, L x = y

theorem same_points (v : clean R M τ) (x : A) :
    ¬covered R M τ x ↔ occupied (residual R M τ) x := by
  constructor
  · intro t
    by_contra e
    exact t (fun y j => all_hits R M τ v j (fun a => e ⟨y,a⟩))
  rintro ⟨y,j⟩ b
  obtain ⟨L,h,e⟩ := b y (inc R M τ _ j)
  exact only_hits R M τ j h e

end QIso.Sparse

