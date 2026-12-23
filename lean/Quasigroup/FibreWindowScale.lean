import Quasigroup.FibreScaleInner
import Quasigroup.FibreScaleSlots
import Quasigroup.FibreSlotBound

/-! Roots, pivot positions and graph positions have different exponents. The pivot cutoff retains the product of the group and row coefficients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing FibreScale KnownBoard Clifford PrimeCuts
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
include w

open RowCost FibreLink

theorem rows : 80*tableZ n ε^2+1 ≤ tableZ n ε^3 := by
  have h : 81 ≤ tableZ n ε := le_trans (by decide : 81 ≤ 10^36) w.core.ready.largeZ
  have t := Nat.one_le_pow 2 (tableZ n ε) (by omega)
  rw [pow_succ]
  exact le_trans (by omega : 80*tableZ n ε^2+1 ≤ tableZ n ε^2 * 81) (Nat.mul_le_mul_left _ h)

theorem enough : 2*(80*tableZ n ε^2+1)*tableZ n ε ≤ costLog n := by
  have h : tableZ n ε ^ 15 ≤ costLog n := by
    exact_mod_cast w.core.ready.fit.trans (log_upper w.core.big)
  have z := w.many
  refine (Nat.mul_le_mul (Nat.mul_le_mul (show 2 ≤ tableZ n ε by omega) (rows w)) le_rfl).trans ?_
  rw [←pow_succ',←pow_succ]
  exact (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 15)).trans h

theorem root_room : 8*limit (tableZ n ε) ≤ costLog n := by
  have h := enough w
  have z := w.many
  have := arity (show 1 ≤ tableZ n ε by omega)
  exact le_trans (by omega : 8*limit (tableZ n ε) ≤ 2*(80*tableZ n ε^2+1))
    ((Nat.le_mul_of_pos_right _ (by omega)).trans h)

def profile (w : FibreScale.Ready n c ε) (k : ℕ) : Limits :=
  ⟨6+k,80*tableZ n ε^2,costLog n,tableZ n ε,positive w.toReady,enough w⟩

include top in
theorem slots : (profile w k).slots ≤ NameBoard.limit (enlarge n ε) (tune ε) := by
  unfold Limits.slots Limits.cut NameBoard.limit NameBoard.width NameBoard.cut
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul ?_ (PrimeCuts.log_monotone (expands w.toReady))
  dsimp only [profile]
  have z := positive w.toReady
  have q : 100*(6+k+1) ≤ tableZ n ε^7 := le_trans (by omega) (stretch w top)
  have b := Nat.mul_le_mul (Nat.mul_le_mul q (rows w)) (le_refl (tableZ n ε))
  rw [←pow_add,←pow_succ,show (7+3+1:ℕ) = 11 by decide] at b
  have x := (Nat.pow_le_pow_right z (by decide : 11 ≤ 16)).trans (higher_floor w)
  have t := (rows w).trans (Nat.pow_le_pow_right z (by decide : 3 ≤ 11))
  omega

theorem graph_size : n^(481*tableZ n ε^8) ≤ NameBoard.limit (enlarge n ε) (tune ε) := by
  refine (Nat.pow_le_pow_left (binary w.core.big) _).trans ?_
  rw [←pow_mul,Nat.mul_comm,NameBoard.limit,NameBoard.width,NameBoard.cut]
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul ?_ (PrimeCuts.log_monotone (expands w.toReady))
  have := (Nat.pow_le_pow_right (positive w.toReady) (by decide : 8 ≤ 16)).trans (higher_floor w)
  omega

end QIso.FibreWindow

