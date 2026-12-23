import Quasigroup.ForecastIndexed

/-! Compose all the per-slot spectral tests with simultaneous lifting, exact integer scores, and the missing-pattern argument. -/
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
  (h : Config T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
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

def Offset (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (η : ℝ) :=
  Sparse.PointExit (directions n (indicators enc f) (threshold d))
    (fun i => P a p i) (lists a p enc f xs ys n T d) (tau d η) (Sparse.width n (threshold d) C)

def family (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) :=
  Assembly.group a p (lists a p enc f xs ys n T d)

include h modulus size arity primes w fx fy sq c colors all no idx
theorem predict :
    Offset a p enc f xs ys n T d η ∨
    criteria n (family a p enc f xs ys n T d) (threshold d) xs fx L enc f
      (dyadic (single d)) := by
  letI : Nonempty (Fin (sideLen d)) := ⟨⟨0,side_positive h.window⟩⟩
  have j := (route a p h modulus size arity enc f xs ys primes w fx fy sq c).resolve_left no
  have u := (from_index a p h size primes idx).2
  have v : (Fintype.card (Fin (sideLen d)):ℝ)^3 * dyadic (cube d) ≤
      dyadic (single d)^(Fintype.card (Fin (sideLen d))^3) := by
    rw [Fintype.card_fin]
    exact telescope h.window.telescope
  exact Sparse.predict _ _ _ _ _ enc f xs fx L all (base d) (Assembly.separates a p)
    (independent a p _) j.2.2 u (few h.window f w colors) (dyadic_pos _).le v

end QIso.Forecast

