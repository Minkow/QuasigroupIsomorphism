import Quasigroup.ForecastEarly

/-! The two failures in the quadratic solver both yield nonzero dual vectors. No test requires a quadratic lift when a diagonal already obstructs it. -/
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
variable {shape : Plot.Shape.{s}}
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : (Plot.Cell shape) ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) (Plot.Cell shape)]
  (h : Costs T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
open Score
variable {C : Type i} [Fintype C] {Z : Type j} (enc : Z ↪ (C → Bool)) (f : (Plot.Cell shape) → Z)
  (xs : List (Plot.Cell shape)) (ys : ∀ i, List (V i →+ ZMod (p i)))
  {W : ℕ}
variable (primes : ∀ i, p i ≤ 2^T) (w : W ≤ T)
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (sq : Squarefree n) (c : Fintype.card C ≤ 2^budget d)
open Predictor
variable (colors : (univ.image (observe (I := Fin (sideLen d)) f)).card ≤
    2^colorBits W (3*T*sideLen d))
  (L : List Z) (all : ∀ x, x ∈ L)
variable (no : ¬Interrupt a p enc f xs ys n T W d)
  (idx : Indexed a p (lists a p enc f xs ys n T d) (lengthCap η) d)

include h modulus size primes c idx in
theorem late (cert : Checked a p enc f xs ys n T d)
    (bad : Plot.obstruction n (family a p enc f xs ys n T d) (threshold d) xs fx enc f) :
    SmallExit a p enc f xs ys fx n T d η := by
  let M := family a p enc f xs ys n T d
  have j : Fintype.card M ≤ 2^budget d :=
    (from_index a p h.toConfig size primes idx).1
  have accepted := (accepts_iff (T := T) (d := d) (n := n) a p enc f xs ys).mpr j
  rcases bad with ⟨b,φ,v,k,_⟩|⟨good,t⟩
  · have y : Tiny (diagonals n M) d η :=
      ⟨density_price h (b.trans (diagonal_bound h j)),φ,v,k⟩
    obtain ⟨i,w⟩ := detect a p _ y
    refine ⟨i,.diagonal,cert,?_⟩
    rw [points,if_pos accepted]
    exact w
  let Γ : Set (Pair n (Plot.Cell shape)) :=
    pool (indicators enc f) (start xs good fx) (threshold d)
  obtain ⟨_,cost,φ,v,k⟩ := t
  have u : Tiny (words enc f xs fx n M (threshold d)) d η := by
    rw [words,dif_pos good]
    exact ⟨density_price h ((add_count _).trans
      (cost.trans (word_bound h j c modulus (key_count M j)))),φ,(additive_iff φ).mpr v,k⟩
  obtain ⟨i,w⟩ := detect a p _ u
  refine ⟨i,.relation,cert,?_⟩
  rw [points,if_pos accepted]
  exact w

end QIso.Forecast

