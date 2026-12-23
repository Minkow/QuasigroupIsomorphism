import Quasigroup.SparseBlocks
import Quasigroup.ScoreAlternative

/-! From projected relations to simultaneous Fourier control. The short-list budget is charged before the zero test, while all bad directions are charged only once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t s
variable {A : Type u} [AddCommGroup A] [Fintype A]
  {J : Type t} [Fintype J] {Y : J → Type w}
  [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
  (R : A → Finset (Dual A)) (π : ∀ i, Dual A → Y i)
  (M : ∀ i, Finset (A →+ Y i)) (τ : ℝ) (D : AddSubgroup (Form A))
variable (P : ∀ i, Dual A →+ Y i)
  {K : J → Type s} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Module (K i) (Y i)]
  {I : Type v} [Fintype I] [DecidableEq I]
  (S : ∀ i, Scale (A × Y i)) {γ : ℝ}

def PointExit (W : ℝ) :=
  ∃ i, num (values (projected R π i) (M i) τ) ≤ num (M i)*(W/τ) ∧
    ∃ y ∈ values (projected R π i) (M i) τ, y ≠ 0

theorem all_components {W : ℝ} (thinR : thin R W) (h : Separates (fun i => P i))
    (p : IndependentBlocks M D P)
    (d : Routed (K := K) (I := I) R (fun i => P i) M τ S (γ := γ)) :
    PointExit R (fun i => P i) M τ W ∨
      ∃ bad, density bad ≤ Fintype.card J * γ ∧ Score.Covered D bad R := by
  by_cases e : ∀ i, clean (projected R (fun j => P j) i) (M i) τ
  · exact Or.inr ⟨_,bad_bound _ _ _ _ _ d e,
      patch _ _ _ _ _ h (blocks _ _ _ p)⟩
  push_neg at e
  obtain ⟨i,v⟩ := e
  exact Or.inl ⟨i, (alternative _ _ _ _ (d i)
    (projects R (fun j => P j) thinR i)).resolve_right (fun y => v y.1)⟩

open Score
universe c
variable {C : Type c} [Fintype C] (F : C → A → ℤ)
  {n : ℕ} [NeZero n] [Module (ZMod n) A] {b : ℕ}

def width (n b : ℕ) (C : Type*) [Fintype C] : ℝ :=
  ((Fintype.card C*(n*b^2) : ℕ) : ℝ)

theorem spectral_size (s : 0 < b) (h : ∀ c, Small (complex (F c))) :
    thin (directions n F b) (width n b C) :=
  fun x => Nat.cast_le.mpr (direction_limit F s h x)

end QIso.Sparse

