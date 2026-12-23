import Quasigroup.ForecastTests

/-! A true transport preserves all five lists once the source reaches the corresponding test. Defect tests require only the rank bound on one slot. -/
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

include align same fx fy fu fv in
theorem points_move (i : I) (t : Test I) (ok : ValidTest a p enc f xs ys n T d i t) (η : ℝ) :
    carries (out p F i).toEquiv (points a p enc f xs ys fx n T d η i t)
      (points b p enc f' us vs fu n T d η i t) := by
  have slopes_ok := slope_change (n := n) a p enc f xs b f' E F align same us fx fu d
  have move := aligned_family (T := T) (n := n) (d := d)
    a p enc f xs ys b f' E F align same us vs fx fy fu fv
  have caps := cap_change (T := T) (n := n) (d := d)
    a p enc f xs ys b f' E F align same us vs fx fy fu fv
  cases t with
  | vertical =>
    intro y
    exact (Cluster.output_iff E (out p F i) (slopes_ok i)
      (show TightAt a p enc f xs n T d i from ok) fx (fy i) fu (fv i) y).symm
  | horizontal j =>
    rw [points,points]
    apply readings_move a p _ b E F (Fintype.card_congr E.toEquiv) align
    apply additive_move
    intro L
    exact Cluster.error_iff E (out p F j) (slopes_ok j)
      (show TightAt a p enc f xs n T d j from ok) fx (fy j) fu (fv j) _ _
  | offset =>
    exact changes_offset a p enc f xs ys b f' E F align same us vs fx fy fu fv
      (show Checked a p enc f xs ys n T d from ok) i _
  | diagonal =>
    rw [points,points]
    by_cases v : accepts a p enc f xs ys n T d = true
    case neg =>
      rw [if_neg v,if_neg (mt (caps ok).mpr v)]
      intro y
      simp
    rw [if_pos v,if_pos ((caps ok).mp v)]
    apply readings_move a p _ b E F rfl align
    rw [ZMod.ringEquivCongr_refl]
    exact diagonal_change E (move ok)
  | relation =>
    rw [points,points]
    by_cases v : accepts a p enc f xs ys n T d = true
    case neg =>
      rw [if_neg v,if_neg (mt (caps ok).mpr v)]
      intro y
      simp
    rw [if_pos v,if_pos ((caps ok).mp v)]
    apply readings_move a p _ b E F rfl align
    rw [ZMod.ringEquivCongr_refl]
    exact word_change E (move ok) enc f f' same xs us fx fu _

end QIso.Forecast

