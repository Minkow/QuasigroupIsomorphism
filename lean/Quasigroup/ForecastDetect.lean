import Quasigroup.ForecastLinear

/-! Restrict a nonzero functional to one actual input slot. The projection keeps the prime field via exact integer division, including when the additive domain has mixed primes. -/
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
variable {n : ℕ} [NeZero n] (U : Finset (A →+ ZMod n))

def atSlot (i : I) (L : A →+ ZMod n) :=
  (Cluster.primeRow (p i) (L.comp (put a i))).toAddMonoidHom

def readings (i : I) := U.image (atSlot a p i)

include a p in
omit [Fintype A] [∀ i, Fintype (V i)] in
theorem detect (s : Tiny U d η) : ∃ i, Tiny (readings a p U i) d η := by
  obtain ⟨c,L,v,k⟩ := s
  have w : ∃ i, atSlot a p i L ≠ 0 := by
    by_contra! h
    apply k
    apply axis_ext a
    intro i x
    exact (Cluster.row_zero (p := p i) (L.comp (put a i)) x).mp
      (DFunLike.congr_fun (h i) x)
  obtain ⟨i,y⟩ := w
  exact ⟨i,(num_image (atSlot a p i) U).trans c,_,mem_image_of_mem _ v,y⟩

variable {B : Type t} [AddCommGroup B] {W : I → Type u}
  [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod (p i)) (W i)] (b : B ≃+ (∀ i, W i))
  (E : A ≃+ B) (F : ∀ i, V i ≃+ W i) {m : ℕ} [NeZero m] (z : n = m)

omit [Fintype I] [Fintype A] [∀ i, Fintype (V i)] in
theorem slot_move (h : Aligned a b E F) (i : I) (L : A →+ ZMod n) :
    atSlot b p i (Cluster.act E (ZMod.ringEquivCongr z).toAddEquiv L) =
      out p F i (atSlot a p i L) := by
  ext y
  obtain ⟨x,rfl⟩ := (F i).surjective y
  rw [out_at]
  change Cluster.digit (p i) (Cluster.act E _ L (put b i (F i x))) =
    Cluster.digit (p i) (L (put a i x))
  rw [← put_at a b E F h,Cluster.square]
  exact Cluster.digit_change z _

end QIso.Forecast

