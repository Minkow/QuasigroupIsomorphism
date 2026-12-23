import Quasigroup.ForecastCarry

/-! Before forming the batch, either a concrete obstruction is present or all computed slots satisfy the two tests required for transporting centers. -/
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

def TightAt (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (i : I) :=
  Cluster.Tight (slopes (signals a p enc f n d i) xs d) (p i) (width T)
    ((p i)^Cluster.Paper.radius d)

def Checked (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) :=
  (∀ i, TightAt a p enc f xs n T d i) ∧ Clear a p enc f xs ys n T d

include h modulus size arity primes w fx fy sq c
theorem certificate (no : ¬Interrupt a p enc f xs ys n T W d) :
    Checked a p enc f xs ys n T d := by
  have y := (route a p h modulus size arity enc f xs ys primes w fx fy sq c).resolve_left no
  refine ⟨fun i => ?_,y.2.1⟩
  have j : Fintype.card Unit ≤ T := by rw [Fintype.card_unit]; have t := h.window.types; omega
  exact ((Cluster.inspect (unit _) h.valid w j (primes i)
    (fibers a p h modulus enc f c i) fx (fun _ _ e => congrFun e ())).resolve_left
    fun u => no ⟨i,Or.inl u⟩).1

end QIso.Forecast

