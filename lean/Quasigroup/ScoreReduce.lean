import Quasigroup.ScoreStart
import Quasigroup.DigitFactor

/-! The successful branch has a scalar dictionary with logarithmically many entries per key. Its evaluation requires no complex arithmetic and handles ties and empty keys. -/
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
variable [DecidableEq G] (l : List G) (full : ∀ x, x ∈ l)
  (L : List Y) (all : ∀ y, y ∈ L)

variable (p : 0 < b) (good : Regular n M)
  (bounds : Bounds M bad r (1/(b:ℝ)) ε)
  (gr : Covered M bad (directions n (indicators e f) b))
  (few : Few I f) (nd : 0 ≤ δ)
  (slack : (Fintype.card I:ℝ)^3 * ε ≤ δ^(Fintype.card I^3))

include p bounds gr few nd slack all in
theorem reduce [Nonempty I] (h : safe (start l good full) e f b) :
    let Γ : Set (Pair n G) := pool (indicators e f) (start l good full) b
    ∃ a : Fin (slots M) → Option Γ, span a = AddSubgroup.closure Γ ∧
      density (fun x => Predictor.read (values a) e f L (values a x) ≠ f x) ≤
        Fintype.card C * δ := by
  let D := start l good full
  let m := sub_valid (indicators e f) D b
  obtain ⟨a,v⟩ := short m h
  refine ⟨a,v,?_⟩
  have eq (x : G) := Predictor.reduce e f L m h all a v x
  simp_rw [eq]
  exact loss D e f p bounds gr few nd slack h

end QIso.Fourier.Score

