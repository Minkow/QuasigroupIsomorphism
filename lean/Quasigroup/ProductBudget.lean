import Quasigroup.NeighborCount
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The weaker k^k collision estimate is already sufficient under
the literal size assumption. -/
set_option autoImplicit false
namespace QIso.Geometry
variable {m n s k C : ℕ}

theorem product_slack (hc : 2 ≤ C) (hs : 1 ≤ s) (hk : k ≤ s) (big : (C*s)^(100*s) ≤ m) :
    0 < m ∧ 2*(k*C^k) ≤ m ∧ 2*(k*C^2)^k < m ∧ (C^2)^k*(C^2)^k < m := by
  let v := C*s
  have c : C ≤ v := Nat.le_mul_of_pos_right _ hs
  have t : k ≤ v := hk.trans (Nat.le_mul_of_pos_left _ (by omega))
  have p : 1 < v := by omega
  have e (j : ℕ) (h : j < 100*s) : v^j < m := (Nat.pow_lt_pow_right p h).trans_le big
  have cap : k*C^2 ≤ v^3 := by rw [pow_succ' v 2]; exact Nat.mul_le_mul t (Nat.pow_le_pow_left c _)
  refine ⟨(pow_pos (by omega : 0 < v) (100*s)).trans_le big,?_,?_,?_⟩
  · calc
      _ ≤ v*(v*v^k) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul t (Nat.pow_le_pow_left c _))
      _ = v^(k+1+1) := by rw [← pow_succ',← pow_succ']
      _ ≤ _ := (e _ (by omega)).le
  · calc
      _ ≤ v*(v^3)^k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left cap _)
      _ = v^(3*k+1) := by rw [← pow_mul,← pow_succ']
      _ < _ := e _ (by omega)
  calc
    _ = C^(2*k+2*k) := by rw [pow_add,pow_mul]
    _ ≤ v^(2*k+2*k) := Nat.pow_le_pow_left c _
    _ < _ := e _ (by omega)

noncomputable def tupleLength (α : ℝ) := ⌈2/α⌉₊+4

theorem tuple_limit {α : ℝ} (ha : 0 < α) (hn : 0 < n) (hm : 0 < m)
    (marker : (n : ℝ)^α ≤ m) : m*n ≤ m^tupleLength α := by
  have h := (div_le_iff₀ ha).mp (Nat.le_ceil (2/α))
  have nn : (1 : ℝ) ≤ ↑n := by exact_mod_cast hn
  have step : (n : ℝ) ≤ (m : ℝ)^⌈2/α⌉₊ := by
    have c := Real.rpow_le_rpow_of_exponent_le nn (show (1:ℝ) ≤ α*⌈2/α⌉₊ by linarith)
    rw [Real.rpow_one,Real.rpow_mul_natCast (by linarith)] at c
    exact c.trans (pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) marker _)
  have lo : n ≤ m^⌈2/α⌉₊ := by exact_mod_cast step
  exact (Nat.mul_le_mul_left m lo).trans (by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hm (by unfold tupleLength; omega))

theorem collision_limits (hc : 2 ≤ C) (hs : 1 ≤ s) (hk : k ≤ s) (big : (C*s)^(100*s) ≤ m)
    (hn : 0 < n) (limit : m*n ≤ m^k) :
    2*((k*C^2)^k*n) < m^k ∧ (C^2)^k*((C^2)^k*n) < m^k := by
  obtain ⟨_,_,e,f⟩ := product_slack hc hs hk big
  rw [← mul_assoc,← mul_assoc]
  exact ⟨(Nat.mul_lt_mul_of_pos_right e hn).trans_le limit,
    (Nat.mul_lt_mul_of_pos_right f hn).trans_le limit⟩

end QIso.Geometry
