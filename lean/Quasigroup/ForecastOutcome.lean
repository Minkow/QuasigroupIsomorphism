import Quasigroup.ForecastPredict

/-! The table-level conclusion includes the size of the key and total error after decoding the full color, with the original modulus unchanged. -/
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
  (h : Config T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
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

theorem key_count {X : Type u} [AddCommGroup X] [Fintype X] (D : AddSubgroup (Form X))
    (o : Fintype.card D ≤ 2^k) : slots D ≤ k+1 := by
  have y := Nat.log_mono_right (b := 2) o
  rw [Nat.log_pow (by decide : 1 < 2)] at y
  rw [Predictor.slots,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right y 1

def Accurate (f : Plot.Cell shape → Z) (n d : ℕ) :=
  ∃ key : Plot.Key shape Z, key.k ≤ budget d + 1 ∧ key.m = n ∧
    density (fun x => key.evaluate x ≠ f x) ≤ dyadic (finalBits d)

include h modulus size arity primes w fx fy sq c colors all no idx
theorem outcome :
    Offset a p enc f xs ys n T d η ∨
    Plot.obstruction n (family a p enc f xs ys n T d) (threshold d) xs fx enc f ∨
    Accurate f n d := by
  rcases predict a p h modulus size arity enc f xs ys primes w fx fy sq c colors L all no idx
    with u|v
  · exact Or.inl u
  apply Or.inr
  rcases Plot.outcome _ _ _ _ _ _ _ _ v with j|⟨key,x,y,b⟩
  · exact Or.inl j
  have z := (from_index a p h size primes idx).1
  exact Or.inr ⟨key,x.le.trans (key_count _ z),y,b.trans (final_error h.window c)⟩

end QIso.Forecast

