import Quasigroup.PaletteWitness

/-! The table test now has three outcomes. Only a concrete unary fiber, an independent tuple, or a small family of actual center maps can be returned before the shared batch. -/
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

def Unresolved (W d : ℕ) (f : Plot.Cell shape → Z) :=
  Nonempty (Failure W 1 (panel f (sideLen d)))

include h modulus size arity primes w sq in
theorem alternative (len : shape.length ≤ T) (inv : 1 ≤ η*W) (cap : H.card ≤ 2^prefixBits T) :
    Unresolved W d f ∨ VectorExit a p f b H target d η ∨
    ∃ c : Code f d, Ready a p f n T d c ∧
      (Indexed a p (centers a p f n T d c) (lengthCap η) d →
        VectorExit a p f b H target d η ∨ Accurate f n d) := by
  by_cases ok : Passed W 1 (panel f (sideLen d))
  · obtain ⟨c,r|r⟩ := step a p h modulus size arity f primes w sq b H target len inv cap ok
    · exact Or.inr (Or.inl r)
    exact Or.inr (Or.inr ⟨c,r⟩)
  exact Or.inl (decision.mpr ok)

include align same in
omit [Fintype I] in
theorem preserve {c : Code f d} (u : Ready a p f n T d c) (i : I) :
    Cluster.Paired E (out p F i) (centers a p f n T d c i)
      (lists b p c (encode f ∘ f') (enumeration _) (fun _ => enumeration _) n T d i) :=
  carried a p c (encode f ∘ f) (enumeration _) (fun _ => enumeration _)
    b (encode f ∘ f') E F align (fun x => congrArg (encode f) (same x))
    (enumeration _) (fun _ => enumeration _) (all _) (fun _ => all _)
    (all _) (fun _ => all _) u.1 i

end QIso.Palette

