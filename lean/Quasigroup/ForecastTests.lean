import Quasigroup.ForecastPhase
import Quasigroup.ForecastCutoff

/-! Five concrete lists for one output type. Each comes with a source test sufficient for transport, independent of the target prefix. -/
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
variable (fx : ∀ x, x ∈ xs)

inductive Test (I : Type v)
  | vertical
  | horizontal (j : I)
  | offset
  | diagonal
  | relation

def ValidTest (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (i : I) : Test I → Prop
  | .vertical => TightAt a p enc f xs n T d i
  | .horizontal j => TightAt a p enc f xs n T d j
  | _ => Checked a p enc f xs ys n T d

def points (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (η : ℝ) (i : I) :
    Test I → Finset (V i →+ ZMod (p i))
  | .vertical => vertical (p i) (signals a p enc f n d i) xs (ys i) T d
  | .horizontal j =>
    readings a p (additive (horizontal (p j) (signals a p enc f n d j) xs (ys j) T d)) i
  | .offset => Sparse.values (signals a p enc f n d i)
      (lists a p enc f xs ys n T d i) (tau d η)
  | .diagonal => if accepts a p enc f xs ys n T d then
      readings a p (diagonals n (family a p enc f xs ys n T d)) i else ∅
  | .relation => if accepts a p enc f xs ys n T d then
      readings a p (words enc f xs fx n (family a p enc f xs ys n T d) (threshold d)) i else ∅

def SmallExit (n : ℕ) [NeZero n] [Module (ZMod n) A] (T d : ℕ) (η : ℝ) :=
  ∃ i t, ValidTest a p enc f xs ys n T d i t ∧ Tiny (points a p enc f xs ys fx n T d η i t) d η

end QIso.Forecast

