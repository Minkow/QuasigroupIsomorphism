import Quasigroup.FibreScaleRoom

/-! The number of explicit colors is bounded with the inner parameter. This estimate permits any order coefficient up to 10k + 100 and row coefficient up to 12. -/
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

theorem wider :
    (1000*(k+16)) * tableZ n ε ≤ tableZ (enlarge n ε) (tune ε) := by
  have z := w.many
  refine (Nat.mul_le_mul_right _ (stretch w top)).trans ?_
  rw [←pow_succ]
  exact (Nat.pow_le_pow_right (by omega) (by decide : 8 ≤ 16)).trans (higher_floor w)

theorem slots_of (l : Limits) (order : l.group ≤ 10*k+100)
    (count : l.rows ≤ 12) (z : l.z ≤ tableZ n ε) (d : l.d ≤ costLog n) :
    l.slots ≤ NameBoard.limit (enlarge n ε) (tune ε) := by
  unfold Limits.slots Limits.cut NameBoard.limit NameBoard.width NameBoard.cut
  apply Nat.pow_le_pow_right (by decide)
  refine Nat.mul_le_mul ?_ (d.trans (PrimeCuts.log_monotone (expands w.toReady)))
  have h : 100*(l.group+1)*(l.rows+1) ≤ 20*(1000*(k+16)) :=
    (Nat.mul_le_mul_right _ (show 100*(l.group+1) ≤ 100*(10*k+100+1) by omega)).trans
      ((Nat.mul_le_mul_left _ (show l.rows+1 ≤ 13 by omega)).trans (by omega))
  have g := Nat.mul_le_mul h z
  rw [Nat.mul_assoc 20] at g
  have f := g.trans (Nat.mul_le_mul_left 20 (wider w top))
  have := w.lifted.many
  omega

theorem slots :
    (profile w.toReady k).slots ≤ NameBoard.limit (enlarge n ε) (tune ε) :=
  slots_of w top _ (by dsimp [profile]; omega) (by change 6 ≤ 12; decide) le_rfl le_rfl

end QIso.FibreScale

