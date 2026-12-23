import Quasigroup.ZDensity
import Quasigroup.OrbitCoordinates

/-! Uniform (F16) and the amortized dimension inequality in (Z12).
The stronger lower bound on m is only used when charging growth. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Entropy Window FSize Rank
universe u v
namespace ZScale
variable {z n : ℕ} {a b m : ℝ}

theorem slack (hz : large z) :
    1 + 24 * (z:ℝ) + 21 * (10^35*(z:ℝ)^7) / 32 ≤ 10^36 * (z:ℝ)^7 := by
  have p : 1 ≤ (z:ℝ) := by exact_mod_cast hz.pos
  have r := le_self_pow₀ p (by decide : 7 ≠ 0)
  linarith

theorem margin (hz : large z) :
    3 * (10^36 * (z:ℝ)^7) ≤ (z:ℝ)^14 := by
  have t : 3*10^36 ≤ z^7 :=
    (show 3*10^36 ≤ (10^36:ℕ)^7 by decide).trans (Nat.pow_le_pow_left hz 7)
  calc
    _ = (3*10^36) * (z:ℝ)^7 := by ring
    _ ≤ (z:ℝ)^7 * (z:ℝ)^7 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast t) (by positivity)
    _ = _ := by ring

theorem Ready.charge (h : Ready n z) (largeM : Real.logb 2 n / z ≤ m)
    (left : m ≤ a + 10^36*(z:ℝ)^7) (right : b ≤ m + 10^36*(z:ℝ)^7) :
    Real.logb 2 n / (2*z) ≤ a ∧ b ≤ 2*a := by
  have p : (0:ℝ) < z := by exact_mod_cast h.largeZ.pos
  have hz : (z:ℝ)^14 ≤ Real.logb 2 n / z := (le_div_iff₀ p).mpr
    (by rw [← pow_succ]; exact h.fit)
  have g := (margin h.largeZ).trans hz
  rw [show Real.logb 2 n / (2*z) = (Real.logb 2 n / z)/2 by ring]
  constructor <;> linarith [show (0:ℝ) ≤ 10^36*(z:ℝ)^7 by positivity]

end ZScale
namespace Layout
open ZScale
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k z : ℕ} {vy : VeblenYoung.{v}}
    {G : OrbitData P Ω (bound z) M}
    (U : Layout G A (z^12) k (depth z) vy)

theorem prime_le : U.prime ≤ 2*bound z^3 :=
  (Nat.le_of_dvd (Nat.zero_lt_of_lt (U.seeds.world vy (by decide)).order) U.dvd).trans U.order.le

theorem prime_length (hz : large z) : Real.logb 2 U.prime ≤ 25*(z:ℝ) := by
  have len := (lg_mono U.hp.pos U.prime_le).trans (prime_bits z)
  have e : lg U.prime ≤ 25*z := by have := hz.pos; omega
  exact (lg_interval U.hp.two_le).1.trans (by exact_mod_cast e)

theorem gains (hz : large z) :
    Real.logb 2 (A.card:ℝ) ≤ Real.logb 2 (U.selected.selected.card:ℝ) + 10^36*(z:ℝ)^7 ∧
    logOrder U.selected.V ≤ Real.logb 2 (A.card:ℝ) + 10^36*(z:ℝ)^7 := by
  have upper := U.selected.small
  have lower := U.selected.large
  rw [logarithm] at upper lower
  have len : ((limit U.prime (U.seeds.law vy (by decide) U.fit U.hs).gap):ℝ) ≤ 10^35*(z:ℝ)^7 := by
    exact_mod_cast radius hz.pos U.hp.pos U.prime_le U.gap
  have le := slack hz
  constructor <;> linarith [show (0:ℝ) ≤ 10^35*(z:ℝ)^7 by positivity,
    Nat.cast_nonneg (α := ℝ) z]

theorem charge {n : ℕ} (ready : Ready n z)
    (largeM : Real.logb 2 n / z ≤ Real.logb 2 A.card) :
    Real.logb 2 n / (2*z) ≤ Real.logb 2 U.selected.selected.card ∧
      logOrder U.selected.V ≤ 2 * Real.logb 2 U.selected.selected.card :=
  ready.charge largeM (U.gains ready.largeZ).1 (U.gains ready.largeZ).2

end Layout
end QIso.Geometry
