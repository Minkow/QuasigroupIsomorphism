import Quasigroup.FibreScaleOrder

/-! Pay the added nonabelian weight separately from the logarithmic order. Pullback can increase the matrix kernel even if the list of retained axes is unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable (w : Ready n c ε)
include w
variable (top : k ≤ tableZ n ε ^ 6)
include top

omit top in
theorem unit :
    Real.logb 2 n ≤ KnownBoard.allowance n c ε := by
  have h := Entropy.Window.lg_ge w.core.big
  have f : 1 ≤ KnownBoard.factor c := by
    unfold KnownBoard.factor tableConstant
    linarith [linear_pos (c:ℝ)]
  have z : 1 ≤ (tableZ n ε:ℝ) := by linarith [w.core.large]
  have r : 1 ≤ Real.sqrt (Real.logb 2 n) := by simpa using Real.sqrt_le_sqrt h
  exact (le_mul_of_one_le_right (by linarith : 0 ≤ Real.logb 2 n) r).trans
    (le_mul_of_one_le_left (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (one_le_mul_of_one_le_of_one_le f (one_le_pow₀ z)))

omit top in
theorem times :
    (tableZ n ε:ℝ)^7 * KnownBoard.allowance n c ε ≤
      KnownBoard.allowance (enlarge n ε) c (tune ε) := by
  let z := (tableZ n ε:ℝ)
  let Z := (tableZ (enlarge n ε) (tune ε):ℝ)
  have zZ : z ≤ Z := by
    unfold z Z
    exact_mod_cast (Nat.le_self_pow (by decide : 16 ≠ 0) (tableZ n ε)).trans (higher_floor w)
  have p := Entropy.Window.lg_ge w.core.big
  have r := Real.sqrt_le_sqrt (higher w)
  have f : 0 ≤ KnownBoard.factor c := by
    unfold KnownBoard.factor tableConstant
    linarith [linear_pos (c:ℝ)]
  have t : 0 ≤ Real.logb 2 (enlarge n ε) := by linarith [higher w]
  unfold KnownBoard.allowance
  rw [mul_left_comm,←mul_assoc ((tableZ n ε:ℝ)^7),←log_eq]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold z; positivity) zZ 3) f)
    (mul_le_mul_of_nonneg_left r t) (by positivity) (by positivity)

theorem mass :
    8*((k:ℝ)+1)*(costLog n:ℝ) + KnownBoard.allowance n c ε ≤
      KnownBoard.allowance (enlarge n ε) c (tune ε) := by
  let B := KnownBoard.allowance n c ε
  have b : 0 ≤ B := le_trans (by linarith [Entropy.Window.lg_ge w.core.big]) (unit w)
  have d := (rounding w).trans (mul_le_mul_of_nonneg_left (unit w) (by norm_num : (0:ℝ) ≤ 2))
  have v : 16*((k:ℝ)+1)+1 ≤ (tableZ n ε:ℝ)^7 := by linarith [weight w top]
  refine (add_le_add (mul_le_mul_of_nonneg_left d
    (by positivity : 0 ≤ 8*((k:ℝ)+1))) le_rfl).trans ?_
  exact (show 8*((k:ℝ)+1)*(2*B)+B = (16*((k:ℝ)+1)+1)*B by ring).trans_le
    ((mul_le_mul_of_nonneg_right v b).trans (times w))

end QIso.FibreScale

