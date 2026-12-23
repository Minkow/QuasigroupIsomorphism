import Quasigroup.ForecastTest

/-! The center lists are functions of the table, the color encoding, and fixed finite point enumerations. Compute the integer score only once before projection. -/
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

def signals (n : ℕ) [NeZero n] [Module (ZMod n) A] (d : ℕ) :=
  Sparse.projected (directions n (indicators enc f) (threshold d)) (fun i => P a p i)

def lists (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) :=
  fun i => selected (p i) (signals a p enc f n d i) xs (ys i) T d

def Interrupt (n : ℕ) [NeZero n] [Module (ZMod n) A] (T W d : ℕ) :=
  ∃ i, Stop (p i) (signals a p enc f n d i) xs (ys i) T W d

def Clear (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) :=
  ∀ i, Cluster.Clear (slopes (signals a p enc f n d i) xs d) ((p i)^Cluster.Paper.radius d)
    xs (ys i) (centerBound (p i) T d)

include h modulus in
omit [Fintype I] [∀ i, Fintype (V i)] [DecidableEq A] in
theorem fibers (c : Fintype.card C ≤ 2^budget d) (i : I) (x : A) :
    (signals a p enc f n d i x).card ≤ 2^densityBits d :=
  card_image_le.trans ((direction_limit (n := n) _ (base d) (bounded enc f) x).trans
    (count h.window c modulus))

end QIso.Forecast

