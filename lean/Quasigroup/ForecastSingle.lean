import Quasigroup.ForecastExit

/-! Every nonzero point from the five tests is a vector exit of length one. Delete zero also from every spurious target prefix. -/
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

theorem solitary {Y : Type v} [AddCommGroup Y] {p : ℕ} [Fact (Nat.Prime p)]
    [Module (ZMod p) Y] {y : Y} (v : y ≠ 0) :
    LinearIndependent (ZMod p) (fun _ : Fin 1 => y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c z i
  rw [Fin.sum_univ_one] at z
  rw [Subsingleton.elim i 0]
  exact (smul_eq_zero.mp z).resolve_right v

include h fy fu fv in
theorem point_exit (cap : H.card ≤ 2^prefixBits T) (hit : SmallExit a p enc f xs ys fx n T d η) :
    VectorExit a p f b H target d η := by
  obtain ⟨i,t,price,zero,x,_,nz,v⟩ :=
    small_list a p h enc f xs ys b us vs fx fy fu fv H target cap hit
  let D := alternatives a p enc f xs ys b us vs fx fu H target n T d η i t
  have short : ((1:ℕ):ℝ) ≤ η*d :=
    (Nat.cast_le.mpr h.fits.positive).trans (small_length h.fits)
  refine ⟨i,1,fun _ => x,D.image (fun y _ => y),le_rfl,short,solitary nz,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans (price.le.trans ?_)
    unfold unitCost
    push_cast at short ⊢
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · intro y hy
    obtain ⟨u,m,rfl⟩ := mem_image.mp hy
    exact solitary (by rintro rfl; exact zero m)
  intro z hz E F align same
  exact mem_image.mpr ⟨_,v z hz E F align same,rfl⟩

end QIso.Forecast

