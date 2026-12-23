import Quasigroup.ForecastChange
import Quasigroup.ForecastCertificate

/-! True changes of basis carry all the computed centers and their generated form group. The target is allowed to use independent enumeration orders. -/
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
variable (cert : Checked a p enc f xs ys n T d)
include align same fx fy fu fv cert

omit [Fintype I] in
theorem carried (i : I) :
    Cluster.Paired E (out p F i) (lists a p enc f xs ys n T d i)
      (lists b p enc f' us vs n T d i) :=
  Cluster.centers_equiv E _
    (slope_change a p enc f xs b f' E F align same us fx fu d i)
    (cert.1 i) fx (fy i) fu (fv i) (cert.2 i)

theorem aligned_family :
    Reindex.Aligned E (family a p enc f xs ys n T d) (family b p enc f' us vs n T d) :=
  family_move a p b E F align _ _
    (carried a p enc f xs ys b f' E F align same us vs fx fy fu fv cert)

omit [Fintype I] in
theorem changes_offset (i : I) (τ : ℝ) :
    carries (out p F i).toEquiv
      (Sparse.values (signals a p enc f n d i) (lists a p enc f xs ys n T d i) τ)
      (Sparse.values (signals b p enc f' n d i) (lists b p enc f' us vs n T d i) τ) :=
  Cluster.frequent_change E _
    (signal_change a p enc f b f' E F align same d i) τ
    (carried a p enc f xs ys b f' E F align same us vs fx fy fu fv cert i)

end QIso.Forecast

