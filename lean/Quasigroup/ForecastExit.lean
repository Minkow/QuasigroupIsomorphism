import Quasigroup.ForecastDetection

/-! One output slot, one ordered independent tuple, and a finite family of ordered independent images covering all true transporters across all live prefixes. -/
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

def VectorExit (d : ℕ) (η : ℝ) :=
  ∃ (i : I) (c : ℕ) (x : Fin c → (V i →+ ZMod (p i)))
    (L : Finset (Fin c → (U i →+ ZMod (p i)))),
    1 ≤ c ∧ (c:ℝ) ≤ η*d ∧ LinearIndependent (ZMod (p i)) x ∧
    num L ≤ (2:ℝ)^(2*η*d*c) ∧ (∀ y ∈ L, LinearIndependent (ZMod (p i)) y) ∧
    ∀ z ∈ H, ∀ (E : A ≃+ B) (F : ∀ i, V i ≃+ U i), Aligned a b E F →
      (∀ x, target z (E x) = f x) → out p F i ∘ x ∈ L

omit [DecidableEq A] [DecidableEq B] [Fintype I] [∀ i, Fintype (V i)]
  [∀ i, Fintype (U i)] in
theorem overload_list (q : Form) (i : I) (x : Labels T d q A)
    (cap : H.card ≤ 2^d) (size' : Fintype.card B ≤ 2^(d*T))
    (w : W ≤ T) (inv : 1 ≤ η*W)
    (allow : (price T d q+1)*W^10 ≤ d)
    (large : High (p i) T d W (price T d q)
      (readout (p i) (signals a p enc f n d i) T d q x)) :
    VectorExit a p f b H target d η := by
  let D := fun z : J × Labels T d q B =>
    readout (p i) (signals b p enc (target z.1) n d i) T d q z.2
  have j : 0 < W := by
    by_contra! u
    rw [show W=0 by omega] at inv
    norm_num at inv
  obtain ⟨pos,short,count,free,y,hy,r⟩ :=
    offered _ D inv j w (label_pos q) allow large (widened H q cap size')
  refine ⟨i,_,y,_,pos,short,(tuple.mp hy).2,count,free,?_⟩
  intro z hz E F align same
  exact r (z,rename E x) (mem_product.mpr ⟨hz,mem_univ _⟩) (out p F i)
    (moved _ _ _ E (out p F i)
      (signal_change a p enc f b (target z) E F align same d i) q x)

include h size arity in
omit [DecidableEq A] [DecidableEq B] [∀ i, Fintype (U i)] in
theorem overload (w : W ≤ T) (inv : 1 ≤ η*W)
    (cap : H.card ≤ 2^prefixBits T) (hit : Overfull a p enc f n T W d) :
    VectorExit a p f b H target d η := by
  obtain ⟨i,m⟩ := hit
  obtain ⟨q,x,z⟩ := read_high _ m
  have c := cap.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (persistent h.window h.positive))
  by_cases v : Fintype.card B ≤ 2^(d*T)
  · exact overload_list a p enc f b H target q i x c v w inv (label_price h.valid w q) z
  have j : 0 < W := by
    by_contra! u
    rw [show W=0 by omega] at inv
    norm_num at inv
  obtain ⟨pos,short⟩ := temp_length inv j (label_pos q) (label_price h.valid w q)
  have le : W*price T d q ≤ 4*W*(price T d q+1) :=
    Nat.mul_le_mul (by omega) (Nat.le_succ _)
  obtain ⟨y,hy⟩ := found (le.trans z.2.le)
  refine ⟨i,_,y,∅,pos,short,(tuple.mp hy).2,?_,by simp,?_⟩
  · simp only [num,card_empty,Nat.cast_zero]
    positivity
  intro _ _ E
  exact (v ((Fintype.card_congr E.toEquiv).symm.le.trans (cards a size arity))).elim

end QIso.Forecast

