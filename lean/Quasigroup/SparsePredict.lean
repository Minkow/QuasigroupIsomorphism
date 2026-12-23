import Quasigroup.SparseSpectra

/-! Direct conditional prediction from ranks on output grids and nearby slope centers. There is no extra premise about spectral coverage, a particular phase, or consistency of component bases. -/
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
open Score Predictor
universe c d g
variable {C : Type c} [Fintype C] {Z : Type d}
  {n : ℕ} [NeZero n] [Module (ZMod n) A] {b : ℕ}
  (e : Z ↪ (C → Bool)) (f : A → Z)
  {T : Type g} [Fintype T] [DecidableEq T] [Nonempty T]
  [DecidableEq A] (l : List A) (full : ∀ x, x ∈ l)
  (L : List Z) (all : ∀ z, z ∈ L)
  {α r ρ ε δ : ℝ}

structure Estimate (D : AddSubgroup (Form A)) (α r ρ ε : ℝ) : Prop where
  transposes : transposeClosed D
  rank : IsLarge D r
  nr : 0 ≤ r
  ne : 0 ≤ ε
  error : Fintype.card D * r ≤ ρ
  skew : r^2 ≤ (4*ρ^2)^4
  total : α + ((1+3*Fintype.card D)*ρ)^2 + Fintype.card D*(4*ρ^2) ≤ ε^8

omit [DecidableEq A] in
theorem estimate {bad : A → Prop} (a : Estimate D α r ρ ε) (t : density bad ≤ α) :
    Bounds D bad r ρ ε :=
  ⟨a.transposes,a.rank,a.nr,a.ne,a.error,a.skew,
    (add_le_add (add_le_add t le_rfl) le_rfl).trans a.total⟩

include all in
theorem predict (bp : 0 < b) (h : Separates (fun i => P i)) (p : IndependentBlocks M D P)
    (d : Routed (K := K) (I := I) (directions n (indicators e f) b) (fun i => P i) M τ S
      (γ := γ))
    (a : Estimate D (Fintype.card J*γ) r (1/(b:ℝ)) ε)
    (few : Few T f) (nd : 0 ≤ δ) (slack : (Fintype.card T:ℝ)^3 * ε ≤ δ^(Fintype.card T^3)) :
    PointExit (directions n (indicators e f) b) (fun i => P i) M τ (width n b C) ∨
    criteria n D b l full L e f δ := by
  rcases all_components _ M τ D P S (spectral_size _ bp (bounded e f)) h p d with x|⟨bad,t,u⟩
  · exact Or.inl x
  exact Or.inr (prediction e f l full L all bp (estimate _ a t) u few nd slack)

end QIso.Sparse

