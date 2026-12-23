import Quasigroup.SelectionBudget

/-! All powers in (Z9) and (Z10) are evaluated at the same variable
z. The numerical constants here are coarse absolute majorants. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.ZScale
open FSize
variable {z : ℕ}

def density (z : ℕ) : ℝ := 1 / (4*z)
def bound (z : ℕ) : ℕ := 2^(8*z)
def depth (z : ℕ) : ℕ := 10 * tupleLength (density z)^2
abbrev B (z : ℕ) := b (depth z) (bound z)
abbrev P (z : ℕ) := p (depth z) (bound z)
abbrev L (z : ℕ) := a (depth z)

theorem length_eq (z : ℕ) : tupleLength (density z) = 8*z+4 := by
  have e : 2/density z = ((8*z:ℕ):ℝ) := by
    rw [density,div_div_eq_mul_div]
    push_cast
    ring
  rw [tupleLength,e,Nat.ceil_natCast]

theorem positive (hz : 0 < z) : 0 < density z := by unfold density; positivity

theorem lower (hz : 0 < z) : 10 ≤ bound z :=
  le_trans (by decide : 10 ≤ 2^8) (Nat.pow_le_pow_right (by decide) (by omega))

theorem logarithm (z : ℕ) : Real.logb 2 (bound z:ℝ) = 8*z := by
  unfold bound
  push_cast
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
  push_cast
  ring

theorem depth_cap (hz : 0 < z) : depth z ≤ 1440*z^2 := by
  rw [depth,length_eq]
  exact (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (show 8*z+4 ≤ 12*z by omega) 2)).trans_eq
    (by ring)

theorem lines (hz : 0 < z) : L z ≤ 6000*z^2 := by
  have := depth_cap hz
  have := Nat.le_self_pow (by decide : 2 ≠ 0) z
  unfold L a bridge
  omega

theorem slots (hz : 0 < z) : K (depth z) ≤ 3*10^13*z^2 := by
  have h := lines hz
  unfold K
  unfold L at h
  norm_num
  omega

theorem base (hz : 0 < z) : B z ≤ 3*10^15*z^3 := by
  have h := Nat.mul_le_mul (show 10+10*(8*z) ≤ 90*z by omega) (slots hz)
  have up : (10+10*(8*z))*K (depth z) ≤ 27*10^14*z^3 := h.trans_eq (by ring)
  have h' := (depth_cap hz).trans (Nat.mul_le_mul_left 1440
    (Nat.pow_le_pow_right hz (by decide : 2 ≤ 3)))
  unfold B b bound
  rw [Nat.clog_pow _ _ (by decide)]
  norm_num at up ⊢
  omega

theorem scale_cap (hz : 0 < z) : P z ≤ 4*10^16*z^3 := by
  have s := (slots hz).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hz (by decide : 2 ≤ 3)))
  have b' := base hz
  have := Nat.le_self_pow (by decide : 3 ≠ 0) z
  unfold P p
  unfold B at b'
  norm_num at b' s ⊢
  omega

theorem degree (hz : 0 < z) :
    B z + 4 + 3*L z*(B z+L z) ≤ 10^20*z^5 := by
  have h := lines hz
  have b' := base hz
  have s := Nat.pow_le_pow_right hz (by decide : 2 ≤ 3)
  have g : B z + L z ≤ 4*10^15*z^3 := by norm_num at b' ⊢; omega
  have t : 3*L z*(B z+L z) ≤ 72*10^18*z^5 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h) g).trans_eq (by ring)
  have := Nat.pow_le_pow_right hz (by decide : 3 ≤ 5)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) z
  norm_num at b' t ⊢
  omega

end QIso.Geometry.ZScale
