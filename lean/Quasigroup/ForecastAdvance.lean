import Quasigroup.ForecastSingle

/-! The per-table prediction step. Before the shared batch, only rank tests or observable graph defects may return an independent tuple. A successful batch supplies the numbering for the other tests. -/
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
variable {B : Type t} [AddCommGroup B] [Fintype B] [DecidableEq B] [Module (ZMod n) B]
  {U : I → Type u} [∀ i, AddCommGroup (U i)] [∀ i, Fintype (U i)]
  [∀ i, Module (ZMod (p i)) (U i)] (b : B ≃+ (∀ i, U i)) (f' : B → Z)
  (E : Plot.Cell shape ≃+ B) (F : ∀ i, V i ≃+ U i)
  (align : Aligned a b E F) (same : ∀ x, f' (E x) = f x)
  (us : List B) (vs : ∀ i, List (U i →+ ZMod (p i)))
  (fu : ∀ u, u ∈ us) (fv : ∀ i v, v ∈ vs i)
universe z
variable {J : Type z} (H : Finset J) (target : J → B → Z)

include h modulus size arity primes w fx fy sq c colors all fu fv in
theorem advance (inv : 1 ≤ η*W) (cap : H.card ≤ 2^prefixBits T) :
    VectorExit a p f b H target d η ∨
    (Prepared a p enc f xs ys n T d ∧
      (Indexed a p (lists a p enc f xs ys n T d) (lengthCap η) d →
        VectorExit a p f b H target d η ∨ Accurate f n d)) := by
  have tiny := point_exit (n := n) a p h enc f xs ys b us vs fx fy fu fv H target cap
  rcases step a p h modulus size arity enc f xs ys primes w fx fy sq c
      colors L all with big|early|⟨prepared,v⟩
  · exact Or.inl (overload a p h size arity enc f b H target w inv cap big)
  · exact Or.inl (tiny (to_small a p enc f xs ys fx early))
  exact Or.inr ⟨prepared,fun i => (v i).imp_left tiny⟩

include h modulus size arity primes w fx fy sq c colors all fu fv in
theorem after_numbering (inv : 1 ≤ η*W) (cap : H.card ≤ 2^prefixBits T)
    (batch : Prepared a p enc f xs ys n T d →
      Indexed a p (lists a p enc f xs ys n T d) (lengthCap η) d) :
    VectorExit a p f b H target d η ∨ Accurate f n d := by
  rcases advance a p h modulus size arity enc f xs ys primes w fx fy sq c
      colors L all b us vs fu fv H target inv cap with done|⟨u,v⟩
  · exact Or.inl done
  exact v (batch u)

end QIso.Forecast

