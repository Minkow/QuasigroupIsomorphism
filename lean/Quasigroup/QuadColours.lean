import Quasigroup.QuadDictionary

/-! One bound on the number of observed color arrays works simultaneously for all bits. The loss in the final estimate is the bit count of the chosen encoding. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {Γ : Set (Pair n G)} {k : ℕ}
variable {M : AddSubgroup (Form G)}
variable {r ρ ε : ℝ} {bad : G → Prop}
  (m : Γ ⊆ valid n M) (safe : Clean Γ (slots M))
variable {I : Type v} [Fintype I] [DecidableEq I] {C : Type w} [Fintype C] {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y)

def observe (f : G → Y) (a : Arrays I G) (i : Triple I) := f (cell a i)

def Few (I : Type*) [Fintype I] [DecidableEq I] (f : G → Y) :=
  (univ.image (observe (I := I) f)).card < 2^(Fintype.card I^3)

omit [Fintype C] in
theorem few_digits (h : Few I f) (c : C) :
    (univ.image (pattern (I := I) (digit e f c))).card < 2 ^ (Fintype.card I ^ 3) := by
  let p (a : Triple I → Y) := fun i => e (a i) c
  have r : ((univ.image (observe (I := I) f)).image p).card < 2^(Fintype.card I^3) :=
    lt_of_le_of_lt card_image_le h
  rw [image_image] at r
  exact r

def signal (c : C) : G → ℂ := liftR (bit (digit e f c))

theorem colours [Module (ZMod n) G] [Nonempty I]
    (good : Regular n M) (a : Bounds M bad r ρ ε)
    (captured : ∀ c, Captured M bad (signal e f c) ρ)
    (saved : ∀ c, Retains Γ M (signal e f c) ρ)
    (few : Few I f) {δ : ℝ} (nd : 0 ≤ δ)
    (slack : (Fintype.card I:ℝ)^3 * ε ≤ δ^(Fintype.card I^3)) :
    let π := (generate m safe).readout
    density (fun x => dictionary e f π (π x) ≠ f x) ≤ Fintype.card C * δ := by
  apply loss
  intro c
  have u := binary_error m safe I good a (digit e f c) (captured c) (saved c) (few_digits e f few c)
  have v : 0 ≤ mean (errorBit (generate m safe).readout (digit e f c)) :=
    mean_nonneg (by intro x; unfold errorBit; split <;> norm_num)
  exact (pow_le_pow_iff_left₀ v nd (pow_ne_zero 3 Fintype.card_pos.ne')).mp (u.trans slack)

end Predictor

end QIso.Fourier

