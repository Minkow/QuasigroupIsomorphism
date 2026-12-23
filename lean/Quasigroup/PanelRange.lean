import Quasigroup.PanelClear

/-! One eventual lower bound for d suffices for all current arities and all current prime fields. No fixed-parameter estimate is evaluated at a growing value. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
variable {n : ℕ}
open Numbering.Paper Filter

structure Room (d : ℕ) : Prop where
  thin : Thinning.Room d
  middle : Middle.Window d
  bound : ∀ W : ℕ, d+2 ≤ 2^W → 2 ≤ W
  cost : ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
    ∀ η : ℝ, 1 ≤ η*T → Costs T d η

theorem room : ∀ᶠ d : ℕ in atTop, Room d := by
  filter_upwards [Thinning.room,Middle.window,Middle.scale_min 2,Forecast.costs] with d y z e v
  exact ⟨y,z,e,v⟩

structure Range (W T d : ℕ) (η ζ : ℝ) : Prop where
  height : d+2 ≤ 2^W
  width : W ≤ T
  ceiling : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ)
  inverse : 1 ≤ η*W
  price : 1 ≤ ζ*W
  top : η ≤ 1
  rational : ∃ a b, Thinning.Ratio η d a b

variable (ρ : Room d) (q : Range W T d η ζ)
include ρ q

theorem Range.costs : Costs T d η := by
  have v := ρ.bound _ q.height
  have i := q.inverse
  have j : 0 ≤ η := by
    by_contra! k
    linarith [mul_nonpos_of_nonpos_of_nonneg k.le (Nat.cast_nonneg (α := ℝ) W)]
  exact ρ.cost _ (v.trans q.width) q.ceiling η
    (i.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q.width) j))

variable [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]

theorem uniform (cap : H.card ≤ 2^prefixBits T) (len : s.length ≤ T) (small : Small t d)
    (primes : ∀ i, p i ≤ 2^W)
    (large : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V)
    (modulus : n ≤ 2^T) (sq : Squarefree n) :
    Signal H f g e₀ p d η ζ ∨ Accurate f n d := by
  obtain ⟨a,b,v⟩ := q.rational
  have y : 0 < W := lt_of_lt_of_le (by decide) (ρ.bound W q.height)
  exact prediction H f g e₀ p (q.costs ρ) ρ.thin cap len small q.width y q.inverse q.price v
    q.top q.height ρ.middle primes large modulus sq

end QIso.Panel

