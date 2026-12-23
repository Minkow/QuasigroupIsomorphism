import Quasigroup.PaletteRestore

/-! Only one observation needs a palette scan. The binary alphabet and all finite table orders are obtained from the input. Restoring colors preserves both alternatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Palette
open Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {shape : Plot.Shape.{s}}
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : (Plot.Cell shape) ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) (Plot.Cell shape)]
  (h : Costs T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
open Score
variable {Z : Type j} (f : Plot.Cell shape → Z)
  {W : ℕ}
variable (primes : ∀ i, p i ≤ 2^T) (w : W ≤ T)
  (sq : Squarefree n)
variable {B : Type t} [AddCommGroup B] [Fintype B] [DecidableEq B] [Module (ZMod n) B]
  {U : I → Type u} [∀ i, AddCommGroup (U i)] [∀ i, Fintype (U i)]
  [∀ i, Module (ZMod (p i)) (U i)] (b : B ≃+ (∀ i, U i)) (f' : B → Z)
  (E : Plot.Cell shape ≃+ B) (F : ∀ i, V i ≃+ U i)
  (align : Aligned a b E F) (same : ∀ x, f' (E x) = f x)
universe z
variable {J : Type z} (H : Finset J) (target : J → B → Z)

abbrev Code (f : Plot.Cell shape → Z) (d : ℕ) := Alphabet f ↪ (Fin (sideLen d^3) → Bool)

def Ready (n : ℕ) [NeZero n] [Module (ZMod n) (Plot.Cell shape)] (T d : ℕ)
    (c : Code f d) :=
  Prepared a p c (encode f ∘ f) (enumeration _) (fun _ => enumeration _) n T d

def centers (n : ℕ) [NeZero n] [Module (ZMod n) (Plot.Cell shape)] (T d : ℕ)
    (c : Code f d) :=
  lists a p c (encode f ∘ f) (enumeration _) (fun _ => enumeration _) n T d

omit [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]
  [∀ i, Fintype (V i)] [∀ i, Fintype (U i)] [NeZero n] [Module (ZMod n) B]
  [Module (ZMod n) (Plot.Cell shape)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, Module (ZMod (p i)) (U i)] in
theorem decode_exit
    (hit : VectorExit a p (encode f ∘ f) b H (fun z => encode f ∘ target z) d η) :
    VectorExit a p f b H target d η := by
  obtain ⟨i,c,x,L,h,u,v,y,m,g⟩ := hit
  refine ⟨i,c,x,L,h,u,v,y,m,?_⟩
  intro z hz E F align same
  exact g z hz E F align (fun x => congrArg (encode f) (same x))

include h modulus size arity primes w sq in
theorem step (len : shape.length ≤ T) (inv : 1 ≤ η*W) (cap : H.card ≤ 2^prefixBits T)
    (pass : Passed W 1 (panel f (sideLen d))) :
    ∃ c : Code f d,
    VectorExit a p f b H target d η ∨
    (Ready a p f n T d c ∧ (Indexed a p (centers a p f n T d c) (lengthCap η) d →
      VectorExit a p f b H target d η ∨ Accurate f n d)) := by
  have u : 0 < W := by
    by_contra! z
    rw [show W=0 by omega] at inv
    norm_num at inv
  obtain ⟨c⟩ := binary (color_order h.window u w len pass)
  have y : Fintype.card (Fin (sideLen d^3)) ≤ 2^budget d := by
    rw [Fintype.card_fin]
    exact bit_room h.toConfig
  have j := (after_recode f (encode f) (sideLen d)).trans (panel_bound u len pass)
  refine ⟨c,?_⟩
  rcases Forecast.advance a p h modulus size arity c (encode f ∘ f)
      (enumeration _) (fun _ => enumeration _) primes w (all _) (fun _ => all _)
      sq y j (enumeration _) (all _) b (enumeration _) (fun _ => enumeration _)
      (all _) (fun _ => all _) H (fun z => encode f ∘ target z) inv cap with done|⟨ok,k⟩
  · exact Or.inl (decode_exit a p f b H target done)
  exact Or.inr ⟨ok,fun z => (k z).imp (decode_exit a p f b H target) (decode_key f)⟩

end QIso.Palette

