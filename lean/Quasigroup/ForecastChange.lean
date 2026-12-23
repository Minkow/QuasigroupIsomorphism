import Quasigroup.ForecastCarry

/-! Projected directional-score relations and the full agreement lists commute with changes of basis, even for unrelated orders of the finite enumeration. -/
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
variable {B : Type t} [AddCommGroup B] [Fintype B] [DecidableEq B] [Module (ZMod n) B]
  {U : I → Type u} [∀ i, AddCommGroup (U i)] [∀ i, Fintype (U i)]
  [∀ i, Module (ZMod (p i)) (U i)] (b : B ≃+ (∀ i, U i)) (f' : B → Z)
  (E : A ≃+ B) (F : ∀ i, V i ≃+ U i)
  (align : Aligned a b E F) (same : ∀ x, f' (E x) = f x)
  (us : List B) (vs : ∀ i, List (U i →+ ZMod (p i)))
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (fu : ∀ u, u ∈ us) (fv : ∀ i v, v ∈ vs i)

include same
omit [DecidableEq A] [DecidableEq B] in
theorem transport_directions (m : ℕ) (x : A) :
    carries (dual E).toEquiv (directions n (indicators enc f) m x)
      (directions n (indicators enc f') m (E x)) := by
  intro χ
  have v := (Reindex.directions (n := n) enc f f' same m x (dual E χ)).symm
  change _ ↔ (dual E).symm (dual E χ) ∈ _ at v
  rw [AddEquiv.symm_apply_apply] at v
  exact v

include align
omit [DecidableEq A] [DecidableEq B] [Fintype I] [∀ i, Fintype (V i)]
  [∀ i, Fintype (U i)] in
theorem signal_change (d : ℕ) (i : I) (x : A) (y : V i →+ ZMod (p i)) :
    y ∈ signals a p enc f n d i x ↔
      out p F i y ∈ signals b p enc f' n d i (E x) :=
  (pushed _ (out p F i).toEquiv
    (transport_directions (n := n) enc f f' E same (threshold d) x)
    (P a p i) (P b p i) (cast_P a p b E F align i) y).symm

include fx fu in
omit [Fintype I] in
theorem slope_change (d : ℕ) (i : I) :
    Cluster.Paired E (out p F i) (slopes (signals a p enc f n d i) xs d)
      (slopes (signals b p enc f' n d i) us d) :=
  Cluster.qualified E _ (signal_change a p enc f b f' E F align same d i)
    fx fu _

end QIso.Forecast

