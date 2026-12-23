import Quasigroup.ForecastEarly

/-! A nonzero frequent difference found during spectral prediction supplies a source test and one list with the same target budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : A ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) A]
  (h : Costs T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
open Score
variable {C : Type i} [Fintype C] {Z : Type j} (enc : Z ↪ (C → Bool)) (f : A → Z)
  [DecidableEq A] (xs : List A) (ys : ∀ i, List (V i →+ ZMod (p i)))
  {W : ℕ}
variable (primes : ∀ i, p i ≤ 2^T) (w : W ≤ T)
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (sq : Squarefree n) (c : Fintype.card C ≤ 2^budget d)
open Predictor
variable (colors : (univ.image (observe (I := Fin (sideLen d)) f)).card ≤
    2^colorBits W (3*T*sideLen d))
  (L : List Z) (all : ∀ x, x ∈ L)
variable (no : ¬Interrupt a p enc f xs ys n T W d)
  (idx : Indexed a p (lists a p enc f xs ys n T d) (lengthCap η) d)

include h modulus size arity primes w fy sq c no in
theorem off (hit : Offset a p enc f xs ys n T d η) :
    SmallExit a p enc f xs ys fx n T d η := by
  obtain ⟨i,y,k⟩ := hit
  have b := count_centers a p h.toConfig modulus size arity enc f xs ys primes w fx fy sq c no i
  have u := offset_price h (b.trans (center_price h le_rfl)) (count h.window c modulus)
  have r := certificate a p h.toConfig modulus size arity enc f xs ys primes w fx fy sq c no
  exact ⟨i,.offset,r,y.trans u,k⟩

end QIso.Forecast

