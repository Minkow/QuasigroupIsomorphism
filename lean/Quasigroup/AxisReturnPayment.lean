import Quasigroup.AxisReturnReserve
import Quasigroup.AxisReturnUnits

/-! Combine the actual first index, the measured reads and the matrix work in the original scale. A unit remains for an empty reply. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

omit w in
theorem numerical {R q i y x : ℝ} (s : 2 ≤ R) (f : 0 ≤ q) (h : q ≤ R^32)
    (a : i ≤ R) (e : y ≤ q^15) (t : x ≤ 3*i*q^2) :
    1+y+x ≤ R^500 := by
  have lo : 1 ≤ R := by linarith
  have u : y ≤ R^480 :=
    e.trans ((pow_le_pow_left₀ f h _).trans_eq (pow_mul R 32 15).symm)
  have v : x ≤ R^67 := by
    refine t.trans ?_
    have z : 3*i ≤ R^2*R :=
      (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 3)).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith))
    refine (mul_le_mul z (pow_le_pow_left₀ f h _) (by positivity) (by positivity)).trans_eq ?_
    ring
  have b := v.trans (pow_le_pow_right₀ lo (by decide : 67 ≤ 480))
  have p : 1 ≤ R^480 := one_le_pow₀ lo
  calc
    _ ≤ 3*R^480 := by linarith
    _ ≤ R^20*R^480 := mul_le_mul_of_nonneg_right
      ((by nlinarith : 3 ≤ R^2).trans (pow_le_pow_right₀ lo (by decide))) (by linarith)
    _ = _ := (pow_add R 20 480).symm

variable {G : Type u} [Group G] [Finite G] {S : Set G} {i x : ℕ}
    (r : Counted S (AxisScale.limit n i ε) (unitCost n ε))

omit [Finite G] in
theorem after (a : (i:ℝ) ≤ FibreScale.base n ε) (e : x ≤ fuel n ε ^ 15) :
    ((1 + x + work r:ℕ):ℝ) ≤ reserve n c ε := by
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
  refine (numerical (FibreScale.two w) (by positivity) (fuel_le w) a ?_ ?_).trans (spare w)
  · exact_mod_cast e
  exact_mod_cast work_le w r

end QIso.AxisReturn

