import Quasigroup.FibreMeterCache

/-! Cost the setup table and the search separately. Node counts already dominate the number of terminal color calls. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
variable [Finite I] [Finite J] {r : Rate} {l : Limits}
    {R : FibreLink.Matrix G I J} (T : Item G I J r) (S : List G)

def price (l : Limits) (r : Rate) :=
  ((((2^(l.rows*l.d))^2 + l.calls:ℕ):ℝ)) * (1+r.fee)

theorem nonneg (l : Limits) (r : Rate) : 0 ≤ price l r := by
  unfold price Rate.fee KnownBoard.fee
  positivity

theorem charge (U : Cache T S) (a : r.Ledger G) (cap : l.Bounds G I J)
    (h : a.run.nodes + a.run.comparisons ≤ l.calls) :
    ((U.cost+a.total:ℕ):ℝ) ≤ price l r := by
  have f : 0 ≤ r.fee := by unfold Rate.fee KnownBoard.fee; positivity
  have p := Nat.mul_le_mul cap.left cap.right
  rw [←sq] at p
  have b : (a.total:ℝ) ≤ (l.calls:ℝ)*(1+r.fee) := by
    rw [NameBoard.Ledger.total,Nat.cast_add]
    apply le_trans (add_le_add (le_refl _) a.paid)
    simpa only [mul_one,mul_add] using mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr h) (by linarith : 0 ≤ 1+r.fee)
  rw [Nat.cast_add,price,Nat.cast_add,add_mul]
  exact add_le_add ((initial T S U).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr p) (by linarith))) b

end QIso.FibreMeter

