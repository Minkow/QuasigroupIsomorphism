import Quasigroup.ForecastRelations

/-! Run the bounded rank and graph checks on all projected relations. Success supplies the sparse hypotheses for the actual lists. -/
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
variable (primes : ∀ i, p i ≤ 2^T) (w : W ≤ T)
  (fx : ∀ x, x ∈ xs) (fy : ∀ i y, y ∈ ys i)
  (sq : Squarefree n) (c : Fintype.card C ≤ 2^budget d)

include h modulus size arity primes w fx fy sq c

theorem route :
    let M := lists a p enc f xs ys n T d
    Interrupt a p enc f xs ys n T W d ∨
      ((∀ i, (M i).card < (p i)^width T) ∧ Clear a p enc f xs ys n T d ∧
       Sparse.Routed (K := fun i => ZMod (p i)) (I := Fin (side d))
         (directions n (indicators enc f) (threshold d)) (fun i => P a p i)
         M (tau d η) (scale p a h modulus size arity) (γ := rho d)) := by
  by_cases bad : Interrupt a p enc f xs ys n T W d
  · exact Or.inl bad
  have v (i : I) :=
    (check (p i) (signals a p enc f n d i) xs (ys i)
      (S := scale p a h modulus size arity i) h w (primes i)
      (fibers a p h modulus enc f c i) fx (fy i) sq le_rfl le_rfl).resolve_left
      (fun z => bad ⟨i,z⟩)
  exact Or.inr ⟨fun i => (v i).1,fun i => (v i).2.1,fun i => (v i).2.2⟩

theorem count_centers (ok : ¬Interrupt a p enc f xs ys n T W d) :
    ∀ i, (lists a p enc f xs ys n T d i).card ≤ (2^T)^width T := by
  have v := ((route a p h modulus size arity enc f xs ys primes w fx fy sq c).resolve_left ok).1
  exact fun i => (v i).le.trans (Nat.pow_le_pow_left (primes i) _)

end QIso.Forecast

