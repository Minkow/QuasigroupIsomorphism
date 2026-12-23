import Quasigroup.FlagRunScale

/-! The initial number of positions, the repeated signed arity, and the height of the normalized flags fit simultaneously. Field sizes are controlled by the common square-free exponent. -/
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

theorem pos : 0 < s := lt_of_lt_of_le (by decide) r.base
theorem real : (1:ℝ) ≤ s := by exact_mod_cast r.pos
theorem wide : s^2 ≤ 34000*s^6 :=
  (Nat.pow_le_pow_right r.pos (by decide : 2 ≤ 6)).trans
    (Nat.le_mul_of_pos_left _ (by decide))

omit r in
theorem width : 2*s*2*(8400*s^5+1) ≤ 34000*s^6 := by
  have a := Nat.le_self_pow (by decide : 6 ≠ 0) s
  rw [show 2*s*2*(8400*s^5+1) = 33600*s^6+4*s by ring]
  omega

theorem start (base : n ≤ 2^s) (u : m ≤ 2^(d*(2*s))) :
    (n+1)*(m+1) ≤ 2^(4*s*d) := by
  have v (x i : ℕ) (h : x ≤ 2^i) : x+1 ≤ 2^(i+1) := by
    rw [pow_succ]
    have : 0 < 2^i := by positivity
    omega
  refine (Nat.mul_le_mul (v n s base) (v m _ u)).trans ?_
  rw [←pow_add]
  have a := r.base
  have b : 1 ≤ d := (Nat.one_le_pow 10 s r.pos).trans r.large
  have c := Nat.le_mul_of_pos_right s b
  apply Nat.pow_le_pow_right (by decide)
  rw [show d*(2*s) = 2*(s*d) by ring,mul_assoc]
  omega

theorem range : Panel.Range (s^2) (34000*s^6) d (1/(s:ℝ)) ((1/(s:ℝ))^2) := by
  have u := r.real
  have t : 0 < (s:ℝ) := by linarith
  refine ⟨r.exponent.trans (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _)),
    r.wide,r.types,?_,?_,by rw [div_le_iff₀ t]; linarith,?_⟩
  · rw [Nat.cast_pow]
    field_simp
    exact u
  · rw [Nat.cast_pow]
    field_simp
    exact le_rfl
  exact ⟨1*d,s,by simpa using (Thinning.ratio (d := d) (i := 1) r.pos)⟩

end Room

end QIso.FlagRun

