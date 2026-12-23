import Quasigroup.ThinningFuel
import Quasigroup.ThinningOutput

/-! From a single failed color test to ordered images or the intermediate-size problem, including the complete path and its cost in names. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}
variable {J : Type w} (H : Finset J) (D : J → Finset Y)
open Forecast
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  (L : List (X →+ ZMod p)) (M : List (Y →+ ZMod p))
  (full : ∀ y, y ∈ L) (other : ∀ y, y ∈ M)
  (inv : 1 ≤ η*W) (w : 0 < W) (v : 1 ≤ l)
  (old : H.card ≤ 2^(d*l)) (small : Fintype.card Y ≤ 2^d)
variable (xs : List X) (all : ∀ x, x ∈ xs)
  (bound : l ≤ limitArity d) (r : Room d) (k : W ≤ allowance d)
  (prime : p ≤ 2^W) (q : Ratio η d a b) (up : η ≤ 1)
  (ambient : (Fintype.card X:ℝ) ≥ 2^(20*η*d))

def Reduction (p W l d a b : ℕ) [Fact p.Prime]
    [Module (ZMod p) X] [Module (ZMod p) Y] (η : ℝ)
    (L : List (X →+ ZMod p)) (xs : List X) (R : X ≃+ Y → Prop) :=
  ∃ path flag, walk L xs a b W l (fuel d) A = some (path,flag) ∧
    Complete A L W l d (fuel d) η path flag ∧ l+path.length ≤ priceCap d ∧
      (EitherExit p d η R ∨ flag = .middle ∧ Remainder A H D l d η path R)

theorem Reduction.restrict {R U : X ≃+ Y → Prop}
    (h : Reduction A H D p W l d a b η L xs R) (s : ∀ e, U e → R e) :
    Reduction A H D p W l d a b η L xs U := by
  obtain ⟨path,flag,run,ok,c,u|⟨m,j⟩⟩ := h
  · exact ⟨_,_,run,ok,c,Or.inl (u.restrict s)⟩
  exact ⟨_,_,run,ok,c,Or.inr ⟨m,j.restrict _ _ _ s⟩⟩

include full other inv w v old small all bound r k prime q up ambient in
theorem reduce (bad : Palette.Bad (Palette.cutoff W l) A) :
    Reduction A H D p W l d a b η L xs (Related H A D) := by
  have z := initial A bad
  have enough : η*d/10 ≤ (3/2:ℝ)^fuel d * loss A := by
    have u : η*d ≤ (d:ℝ) := mul_le_of_le_one_left (by positivity) up
    exact (show η*d/10 ≤ (d:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) d]).trans
      ((sufficient d).trans (le_mul_of_one_le_right (by positivity) ((start_one w).trans z.le)))
  have seed : Seed A p a b W l := ⟨valid _ bad,z,fun _ => substantial _ bad w prime⟩
  obtain ⟨path,flag,run,ok⟩ := finish A L xs full all w prime q (r.margin inv k w)
    ambient _ v seed enough
  have y : l + fuel d ≤ priceCap d := (Nat.add_le_add bound (le_refl _)).trans r.names
  have fit := (Nat.mul_le_mul (Nat.succ_le_succ y) (Nat.pow_le_pow_left k 10)).trans r.card
  exact ⟨_,_,run,ok,(Nat.add_le_add (le_refl _) ok.1).trans y,
    output A H D L M full other inv w v old small fit ok⟩

end QIso.Thinning

