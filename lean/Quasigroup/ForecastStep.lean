import Quasigroup.ForecastLate
import Quasigroup.ForecastOffsets

/-! The order of tests is explicit. A failed rank or defect test needs no numbering. A successful test supplies just one conditional obligation to the batch routine. -/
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
variable {shape : Plot.Shape.{s}}
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : (Plot.Cell shape) ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) (Plot.Cell shape)]
  (h : Costs T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
open Score
variable {C : Type i} [Fintype C] {Z : Type j} (enc : Z ↪ (C → Bool)) (f : (Plot.Cell shape) → Z)
  (xs : List (Plot.Cell shape)) (ys : ∀ i, List (V i →+ ZMod (p i)))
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

def Prepared (n : ℕ) [NeZero n] [Module (ZMod n) (Plot.Cell shape)] (T d : ℕ) :=
  Checked a p enc f xs ys n T d ∧
    ∀ i, (lists a p enc f xs ys n T d i).card ≤ (2^T)^width T

include h modulus size arity primes w fx fy sq c colors all
theorem step :
    Overfull a p enc f n T W d ∨ EarlyExit a p enc f xs ys fx n T d η ∨
    (Prepared a p enc f xs ys n T d ∧
      (Indexed a p (lists a p enc f xs ys n T d) (lengthCap η) d →
        SmallExit a p enc f xs ys fx n T d η ∨ Accurate f n d)) := by
  by_cases bad : Interrupt a p enc f xs ys n T W d
  · exact (early a p h enc f xs ys primes fx fy bad).imp_right Or.inl
  apply Or.inr
  have r := certificate a p h.toConfig modulus size arity enc f xs ys primes w fx fy sq c bad
  refine Or.inr ⟨⟨r,count_centers a p h.toConfig modulus size arity enc f xs ys
    primes w fx fy sq c bad⟩,?_⟩
  intro idx
  rcases outcome a p h.toConfig modulus size arity enc f xs ys primes w fx fy sq c
    colors L all bad idx with u|v|q
  · exact Or.inl (off a p h modulus size arity enc f xs ys primes w fx fy sq c bad u)
  · exact Or.inl (late a p h modulus size enc f xs ys primes fx c idx r v)
  exact Or.inr q

end QIso.Forecast

