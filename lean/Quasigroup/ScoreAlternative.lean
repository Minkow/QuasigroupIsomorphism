import Quasigroup.ScoreExits

/-! Integer-score version of the prediction step. A large graph matrix family, an exception bound and a bound on patterns are its remaining inputs. A failed lift or relation test returns a linear functional. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)
variable {b : ℕ} {C : Type v} [Fintype C] (F : C → G → ℤ)
variable {M : AddSubgroup (Form G)}
variable (O : Origin n M)
variable {Y : Type w} (e : Y ↪ (C → Bool)) (f : G → Y)
  {I : Type t} [Fintype I] [DecidableEq I]
  {bad : G → Prop} {r ε δ : ℝ}

def listSize (n b m c : ℕ) := m * (c*(n*b^2))

omit [Module (ZMod n) G] in
theorem allowance (Γ : Set (Pair n G)) {m : ℕ} (j : Nat.card Γ ≤ m) :
    (combinations n M Γ).card ≤ (1+n*m)^(slots M) := by
  rw [Nat.card_eq_fintype_card] at j
  exact (entries (M := M) Γ).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.mul_le_mul_left n j) 1) (slots M))

variable [DecidableEq G] (l : List G) (full : ∀ x, x ∈ l)
  (L : List Y) (all : ∀ y, y ∈ L)

def criteria (n : ℕ) [NeZero n] [Module (ZMod n) G] (M : AddSubgroup (Form G))
    (b : ℕ) (l : List G) (full : ∀ x, x ∈ l) (L : List Y)
    (e : Y ↪ (C → Bool)) (f : G → Y) (δ : ℝ) :=
  ((diagonals n M).card ≤ Fintype.card M ∧
    ∃ φ ∈ diagonals n M, φ ≠ 0 ∧ ∀ x, φ x + φ x = 0) ∨
  ∃ good : Regular n M,
    let Γ : Set (Pair n G) := pool (indicators e f) (start l good full) b
    Nat.card Γ ≤ listSize n b (Fintype.card M) (Fintype.card C) ∧
    (((combinations n M Γ).card ≤
          (1+n*listSize n b (Fintype.card M) (Fintype.card C))^(slots M) ∧
       ∃ φ : G →+ ZMod n, (φ : G → ZMod n) ∈ combinations n M Γ ∧ φ ≠ 0) ∨
    (Clean Γ (slots M) ∧
     ∃ a : Fin (slots M) → Option Γ, span a = AddSubgroup.closure Γ ∧
        density (fun x => Predictor.read (values a) e f L (values a x) ≠ f x)
          ≤ Fintype.card C*δ))

include all in
theorem prediction [Nonempty I] (p : 0 < b)
    (bounds : Bounds M bad r (1/(b:ℝ)) ε)
    (gr : Covered M bad (directions n (indicators e f) b))
    (few : Few I f) (nd : 0 ≤ δ)
    (slack : (Fintype.card I:ℝ)^3 * ε ≤ δ^(Fintype.card I^3)) :
    criteria n M b l full L e f δ := by
  by_cases good : Regular n M
  · let O := start l good full
    let Γ : Set (Pair n G) := pool (indicators e f) O b
    have j : Nat.card Γ ≤ listSize n b (Fintype.card M) (Fintype.card C) := by
      exact (Nat.card_eq_fintype_card.trans
        (Fintype.card_coe (pool (indicators e f) O b))).trans_le
          (pool_size _ _ p (bounded _ _))
    refine Or.inr ⟨good,j,?_⟩
    by_cases v : Clean Γ (slots M)
    · exact Or.inr ⟨v,Score.reduce e f l full L all p good bounds gr few nd slack v⟩
    exact Or.inl ⟨allowance Γ j,exceptional v⟩
  exact Or.inl ⟨diag_count,irregular good⟩

end QIso.Fourier.Score

