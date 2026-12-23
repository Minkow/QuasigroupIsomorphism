import Quasigroup.PrimeCutsEnvelope

/-! An explicit subquadratic exponent for the product of the local indices, measured in the outer logarithm. This does not include the time for a single branch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000
open Filter
variable {ε : ℝ} {n K C : ℕ}

theorem index_exponent (big : 2 ≤ n) (ep : 0 < ε) (e : ε ≤ 1/7) (L : ℕ) :
    ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
      16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  let x := Real.logb 2 n
  have h : 1 ≤ x := Entropy.Window.lg_ge big
  have g : 0 < x := by linarith
  have b : (costLog n:ℝ) ≤ 2*x := (cost_upper (by omega)).trans
    (by change 1+x ≤ 2*x; linarith)
  obtain ⟨a,_,z,_⟩ := Budget.window h ep.le e
    (show (tableZ n ε:ℝ) = (⌊x^ε⌋₊:ℝ) from rfl)
  have p : 0 < (tableZ n ε:ℝ) := by linarith
  have k : ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ)*(tableZ n ε:ℝ) ≤
      2*(L:ℝ)*(costLog n:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self _ _
  apply le_trans ((le_div_iff₀ p).mpr k)
  change _ ≤ 16*(L:ℝ)*x^((2:ℝ)-ε)
  rw [Real.rpow_sub g,Real.rpow_two,←mul_div_assoc]
  apply (div_le_div_iff₀ p (by positivity)).mpr
  calc
    _ ≤ (2*(L:ℝ)*(2*x)^2)*(2*(tableZ n ε:ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
        (by positivity)) z (by positivity) (by positivity)
    _ = _ := by ring

def margin (C : ℕ) := 2*τ/(4*((C:ℝ)+1))

theorem narrow (C : ℕ) : margin C ≤ τ := by
  rw [margin,div_le_iff₀ (by positivity)]
  unfold τ
  linarith [Nat.cast_nonneg (α := ℝ) C]

theorem choose (C : ℕ) : ∃ h : ℕ, 0 < h ∧ (h:ℝ)⁻¹ < margin C :=
  Budget.choose_exponent (by norm_num [τ]) C

end QIso.PrimeCuts

