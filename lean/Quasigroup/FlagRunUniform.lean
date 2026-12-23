import Quasigroup.FlagRunMargin

/-! Check the hypotheses of the full recursion from the original input sizes. The simultaneous bounds hold for all active types and all reachable flags. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Filter
universe u v w z
variable {d n s m : ℕ}
namespace Room
variable (r : Room d s)
include r

open Carry Wiring

theorem ready {I : Type v} [Fintype I] {A : I → Axis.{u}}
    (sq : Squarefree n) (div : ∀ i, (A i).p ∣ n) (base : n ≤ 2^s)
    (rows : Fintype.card I ≤ s) (volume : Nat.card (Tuple A) ≤ 2^d)
    (positions : m ≤ 2^(d*(2*s))) :
    (configure d n s).Ready A m := by
  have t : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have width := base.trans (Nat.pow_le_pow_right (by decide) t)
  refine ⟨sq,width.trans (Nat.pow_le_pow_right (by decide) r.wide),div,
    fun i => (Nat.le_of_dvd sq.ne_zero.bot_lt (div i)).trans width,
    volume,r.start base positions,r.floor,r.small,r.height rows,Room.width,
    ?_,?_,r.large_factor,r.support,r.enough,r.range⟩
  · change 0 ≤ 50*(s:ℝ)^5
    positivity
  change ⌊168*(50*(s:ℝ)^5)⌋₊ ≤ 8400*s^5+1
  rw [show 168*(50*(s:ℝ)^5) = ((8400*s^5:ℕ):ℝ) by push_cast; ring,Nat.floor_natCast]
  exact Nat.le_succ _

theorem cost_bound (h : (d:ℝ)^σ ≤ s) :
    23*(configure d n s).budget*d ≤ 23*(d:ℝ)^((2:ℝ)-σ) := by
  have a : 0 < (d:ℝ) := Nat.cast_pos.mpr ((Nat.one_le_pow 10 s r.pos).trans r.large)
  rw [Real.rpow_sub a,Real.rpow_two]
  change 23*(1/(s:ℝ)*d)*d ≤ _
  rw [show 23*(1/(s:ℝ)*d)*d = 23*((d:ℝ)^2/s) by ring]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h)
    (by norm_num)

end Room

end QIso.FlagRun

