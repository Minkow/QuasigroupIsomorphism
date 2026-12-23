import Quasigroup.PlotAssemble

/-! Turn the exact score criteria into a scalar table predictor or one of two explicit exceptional lists. The lists are defined before any witness is selected. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot
open Finset Fourier Energy
universe u v w t
variable {s : Shape.{u}} {B : Block.{u}}
variable {t : Shape.{u}} {Z : Type v}
open Restore
open Fourier.Predictor Fourier.Score
variable {C : Type w} [Fintype C]
  (n : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] (M : AddSubgroup (Form (Cell s)))
  (b : ℕ) (l : List (Cell s)) (all : ∀ x, x ∈ l) (L : List Z)
  (e : Z ↪ (C → Bool)) (f : Cell s → Z) {δ : ℝ}

def obstruction :=
  ((diagonals n M).card ≤ Fintype.card M ∧
    ∃ φ ∈ diagonals n M, φ ≠ 0 ∧ ∀ x, φ x + φ x = 0) ∨
  ∃ good : Regular n M,
    let Γ : Set (Pair n (Cell s)) := pool (indicators e f) (start l good all) b
    Nat.card Γ ≤ listSize n b (Fintype.card M) (Fintype.card C) ∧
    (combinations n M Γ).card ≤
        (1+n*listSize n b (Fintype.card M) (Fintype.card C))^(slots M) ∧
    ∃ φ : Cell s →+ ZMod n, (φ : Cell s → ZMod n) ∈ combinations n M Γ ∧ φ ≠ 0

def Approx (k m : ℕ) (f : Cell s → Z) (d : ℝ) :=
  ∃ a : Key s Z, a.k = k ∧ a.m = m ∧ density (fun x => a.evaluate x ≠ f x) ≤ d

theorem outcome (v : criteria n M b l all L e f δ) :
    obstruction n M b l all e f ∨ Approx (slots M) n f (Fintype.card C*δ) := by
  rcases v with a|⟨good,y,t⟩
  · exact Or.inl (Or.inl a)
  rcases t with z|⟨_,c,_,u⟩
  · exact Or.inl (Or.inr ⟨good,y,z⟩)
  let h := sub_valid (indicators e f) (start l good all) b
  let A := Key.build h c (Predictor.read (values c) e f L)
  exact Or.inr ⟨A,rfl,rfl,u⟩

end QIso.Plot

