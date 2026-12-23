import Quasigroup.ForecastRoute

/-! The numbering obligation mentions only the computed generator blocks. All normalized kernel, skew and aggregate error assumptions follow. -/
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

def Indexed (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i)))) (r d : ℕ) :=
  ∃ (m : I → I → ℕ) (B : ∀ i j, Fin (m i j) → V j →+ (V i →+ ZMod (p i))),
    (∀ i j, m i j ≤ r) ∧ Spans a p M B ∧ StrongBlocks p B (rankCut d)

variable {M : ∀ i, Finset (A →+ (V i →+ ZMod (p i)))}
include h size primes in
omit [NeZero n] [Module (ZMod n) A] [Fintype C] [DecidableEq A] in
theorem from_index (b : Indexed a p M (lengthCap η) d) :
    Fintype.card (Assembly.group a p M) ≤ 2^budget d ∧
    Sparse.Estimate (Assembly.group a p M) (Fintype.card I*rho d)
      (Assembly.radius (rankCut d)) (1/(threshold d:ℝ)) (dyadic (cube d)) := by
  obtain ⟨m,B,z,s,v⟩ := b
  have q := Assembly.order a p M B s size primes z
  exact ⟨q.trans (Nat.pow_le_pow_right (by decide) (maps h.window h.fits.few)),
    estimate h.window size h.fits.few q (closed a p M) (large a p M B s v)⟩

omit [Fintype A] [∀ i, Fintype (V i)] [Fintype C] [DecidableEq A]
  [NeZero n] [Module (ZMod n) A] in
theorem indexed_batch {J : Type t} {U : J → Type w} [∀ j, AddCommGroup (U j)]
    (q : J → ℕ) [∀ j, Fact (Nat.Prime (q j))] [∀ j, Module (ZMod (q j)) (U j)]
    (k : I → J) (e : A ≃+ (∀ i, U (k i)))
    (M : ∀ i, Finset (A →+ (U (k i) →+ ZMod (q (k i)))))
    {F : Finset (Token (V := U) q)} {n : J → J → ℕ}
    {B : ∀ i j, Fin (n i j) → Assembly.Matrix (V := U) q i j}
    (ok : Ready q F r (rankCut d) B) (sub : sheet (V := U) q k e M ⊆ F) :
    Indexed e (fun i => q (k i)) M r d :=
  ⟨fun i j => n (k i) (k j),Assembly.restrict q k B,fun i j => (ok (k i) (k j)).1.le,
    spans_shared q k e M ok sub,strong_shared q k ok⟩

end QIso.Forecast

