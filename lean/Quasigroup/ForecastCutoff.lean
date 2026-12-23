import Quasigroup.ForecastSaturation
import Quasigroup.ForecastTransport

/-! A false prefix must not force an oversized phase calculation. The cap is tested on the generated forms, including their transposes. The actual cap test uses only the seeds. -/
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
open Score Predictor
variable {C : Type i} [Fintype C] {Z : Type j} (enc : Z ↪ (C → Bool)) (f : A → Z)
  [DecidableEq A] (xs : List A) (ys : ∀ i, List (V i →+ ZMod (p i)))
  {W : ℕ}
variable {B : Type t} [AddCommGroup B] [Fintype B] [DecidableEq B] [Module (ZMod n) B]
  {U : I → Type u} [∀ i, AddCommGroup (U i)] [∀ i, Fintype (U i)]
  [∀ i, Module (ZMod (p i)) (U i)] (b : B ≃+ (∀ i, U i)) (f' : B → Z)
  (E : A ≃+ B) (F : ∀ i, V i ≃+ U i)
  (align : Aligned a b E F) (same : ∀ x, f' (E x) = f x)
  (us : List B) (vs : ∀ i, List (U i →+ ZMod (p i)))
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (fu : ∀ u, u ∈ us) (fv : ∀ i v, v ∈ vs i)
universe z
variable {J : Type z} (H : Finset J) (target : J → B → Z)

def accepts (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) :=
  (scan (2^budget d) (Assembly.seeds a p (lists a p enc f xs ys n T d)) (2^budget d)).isSome

theorem accepts_iff :
    accepts a p enc f xs ys n T d = true ↔
      Fintype.card (family a p enc f xs ys n T d) ≤ 2^budget d :=
  scan_iff

include align same fx fy fu fv in
theorem cap_change (cert : Checked a p enc f xs ys n T d) :
    accepts a p enc f xs ys n T d = true ↔ accepts b p enc f' us vs n T d = true := by
  have eq := aligned_family a p enc f xs ys b f' E F align same us vs fx fy fu fv cert
  rw [accepts_iff,accepts_iff,Fintype.card_congr eq.maps]

end QIso.Forecast

