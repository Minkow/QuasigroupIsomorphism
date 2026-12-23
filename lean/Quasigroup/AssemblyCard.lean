import Quasigroup.AssemblySpan

/-! Count one rectangular table of coefficients per shape. Type-pair bases shared across many slots are permitted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Assembly
open Finset Fourier Shifts
universe u v w s t i j
variable {A : Type u} [AddCommGroup A] {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)]
  (e : A ≃+ (∀ i, V i))
variable (p : I → ℕ) [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable (M : ∀ i, Finset (A →+ (V i →+ ZMod (p i))))
open Cluster Predictor
variable {n : I → I → ℕ}
  (B : ∀ i j, Fin (n i j) → V j →+ (V i →+ ZMod (p i)))
variable {g T r : ℕ}

omit [∀ i, Module (ZMod (p i)) (V i)] in
theorem code_bound (s : Fintype.card I ≤ T) (l : ∀ i, p i ≤ 2^T)
    (m : ∀ i j, n i j ≤ r) : Fintype.card (Code p n) ≤ 2^(T^3*r) := by
  have row (i j : I) : Fintype.card (Fin (n i j) → ZMod (p i)) ≤ (2^T)^r := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (Nat.pow_le_pow_left (l i) _).trans
      (Nat.pow_le_pow_right (by positivity) (m i j))
  have k (a : ℕ) (h : 0 < a) : ∏ _i : I, a ≤ a^T := by
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right h s
  unfold Code
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _i : I, ((2^T)^r)^T := by
      apply prod_le_prod'
      intro i _
      rw [Fintype.card_pi]
      exact (prod_le_prod' (fun j _ => row i j)).trans (k _ (by positivity))
    _ ≤ (((2^T)^r)^T)^T := k _ (by positivity)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_mul]; congr 1; ring

theorem order [Fintype A] (h : Spans e p M B) (s : Fintype.card I ≤ T)
    (l : ∀ i, p i ≤ 2^T) (m : ∀ i j, n i j ≤ r) :
    Fintype.card (group e p M) ≤ 2^(T^3*r) :=
  (size e p M B h).trans (code_bound p s l m)

end QIso.Assembly

