import Quasigroup.ForecastTestsMove

/-! One source test, one nonzero dual vector, and one union of explicit possibilities. Different target prefixes may have different tables. -/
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

def alternatives (n : ℕ) [NeZero n] [Module (ZMod n) A] [Module (ZMod n) B]
    (T d : ℕ) (η : ℝ) (i : I) (t : Test I) :=
  candidates (points a p enc f xs ys fx n T d η i t).card H
    (fun z => points b p enc (target z) us vs fu n T d η i t)

include h fy fv in
theorem small_list (cap : H.card ≤ 2^prefixBits T) (hit : SmallExit a p enc f xs ys fx n T d η) :
    ∃ (i : I) (t : Test I),
      let D := alternatives a p enc f xs ys b us vs fx fu H target n T d η i t
      num D < unitCost d η ∧ 0 ∉ D ∧
      ∃ x ∈ points a p enc f xs ys fx n T d η i t, x ≠ 0 ∧
      ∀ z ∈ H, ∀ (E : A ≃+ B) (F : ∀ i, V i ≃+ U i), Aligned a b E F →
        (∀ x, target z (E x) = f x) → out p F i x ∈ D := by
  obtain ⟨i,t,v,y⟩ := hit
  obtain ⟨j,w,x,xm,u,bound⟩ := replay _ H
    (fun z => points b p enc (target z) us vs fu n T d η i t) h cap y
  refine ⟨i,t,j,w,x,xm,u,?_⟩
  intro z hz P G agree eq
  exact bound z hz (out p G i) (points_move a p enc f xs ys b (target z) P G agree eq
    us vs fx fy fu fv i t v η)

end QIso.Forecast

