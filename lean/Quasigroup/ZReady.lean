import Quasigroup.ZLength

/-! A common threshold for the two size conditions and the
short-word budget. Only the polynomial degree will matter. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.ZScale
open FSize Entropy Window
variable {z : ℕ}

/-- Sufficient for the displayed constants. No optimization of the
threshold is needed. -/
def large (z : ℕ) := 10^36 ≤ z

theorem large.pos (hz : large z) : 0 < z := lt_of_lt_of_le (by decide) hz

theorem large.size (hz : large z) : 1000000*(P z)^3 ≤ z^12 := by
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_cap hz.pos) 3)).trans ?_
  have t : 1000000*(4*10^16)^3 ≤ z^3 :=
    (show 1000000*(4*10^16)^3 ≤ (10^36:ℕ)^3 by decide).trans (Nat.pow_le_pow_left hz _)
  calc
    _ = (1000000*(4*10^16)^3) * z^9 := by ring
    _ ≤ z^3*z^9 := Nat.mul_le_mul_right _ t
    _ = z^12 := by ring

theorem large.enough (hz : large z) :
    2^60 * wordCost (depth z) (bound z) ≤ words (P z) (z^12) := by
  obtain ⟨_,_,_,pos⟩ := FSize.scale (depth z) (bound z)
  have p : 0 < P z := lt_of_lt_of_le (by decide : 0 < 74) pos
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 10000000*P z)).mpr
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left (2^60) (cost hz.pos))
    (Nat.mul_le_mul_left 10000000 (scale_cap hz.pos))).trans ?_
  have t : 2^60 * 10^24 * (10000000 * (4*10^16)) ≤ z^2 :=
    (show 2^60 * 10^24 * (10000000 * (4*10^16)) ≤ (10^36:ℕ)^2 by decide).trans
      (Nat.pow_le_pow_left hz _)
  calc
    _ = (2^60 * 10^24 * (10000000 * (4*10^16))) * z^10 := by ring
    _ ≤ z^2*z^10 := Nat.mul_le_mul_right _ t
    _ = z^12 := by ring

theorem large.row (hz : large z) : (B z + 3) * (8*z) ≤ z^6 := by
  have t : 32*10^15 ≤ z^2 := (show 32*10^15 ≤ 10^36 by decide).trans
    (hz.trans (Nat.le_self_pow (by decide) _))
  have s : B z + 3 ≤ 4*10^15*z^3 := by
    have h := base hz.pos
    have := Nat.le_self_pow (by decide : 3 ≠ 0) z
    have := hz.pos
    norm_num at h ⊢
    omega
  exact (Nat.mul_le_mul_right _ s).trans (by
    rw [show 4*10^15*z^3*(8*z) = 32*10^15*z^4 by ring]
    exact (Nat.mul_le_mul_right _ t).trans_eq (by ring))

theorem large.row_size (hz : large z) : bound z ^ (B z + 3) ≤ 2^(z^6) := by
  rw [bound,← pow_mul,mul_comm]
  exact Nat.pow_le_pow_right (by decide) hz.row

theorem width (z : ℕ) :
    (bound z * z^12)^(100*z^12) ≤ 2^(2000*z^13) := by
  have s : bound z * z^12 ≤ 2^(20*z) := by
    rw [bound,show 20*z = 8*z+z*12 by ring,pow_add,pow_mul 2 z 12]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  exact (Nat.pow_le_pow_left s _).trans_eq (by rw [← pow_mul]; congr 1; ring)

end QIso.Geometry.ZScale
