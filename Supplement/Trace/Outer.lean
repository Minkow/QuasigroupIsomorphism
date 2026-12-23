import Supplement.Trace.Retain
import Supplement.Colors.Issued
import Quasigroup.RebuiltLimit

/-!
# The binary record of the rebuilt search

The existing source potential supplies strict fuel at the initial vertex.
The bound includes the factor for all role permutations and origins.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Trace
open Equiv Short Glue Follow Agenda KnownBoard Stack Colors PrimeCuts
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
  (P Q : Table (Fin n))

def recordOf := code (script law w P Q) (fuel coeff n) .start

def plain := replay (script law w P Q) (fun _ => false) (fuel coeff n) .start

theorem potential :
    Sized (script law w P Q) (fun x => weight (Rebuilt.measure x)) :=
  (Rebuilt.legal law w (Tally.standard w.core.ready) (Follow.reference P Q)
    (Follow.root w.core.ready)
    (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path).sized

theorem fuel_ok :
    weight (Rebuilt.measure (Rebuilt.Vertex.start :
      Rebuilt.Vertex P Q (Stack.parameters w.core.ready coeff) n c ε)) < fuel coeff n :=
  enough_fuel (Tally.standard w.core.ready).positive (Tally.standard w.core.ready).d_eq
    (le_refl (coeff:ℝ))

theorem plain_reads :
    Reads (plain law w P Q) (recordOf law w P Q) (¬ ∃ g, P.Iso Q g) := by
  apply (replay_reads (potential law w P Q) (fun _ => false) (fuel_ok w P Q)).iff
  rw [← (Rebuilt.priced law w P Q).2.1,Search.empty_iff]
  simp only [collect_iff,Bool.false_eq_true,imp_false,not_exists]
  rfl

theorem tree_length :
    (recordOf law w P Q).length + 1 =
      2*(Rebuilt.search law w P Q).nodes + (Rebuilt.search law w P Q).leaves :=
  length_formula (potential law w P Q) (fuel_ok w P Q)

theorem node_charge (big : 2 ≤ n) (z : ℕ) : 3 ≤ SourcePlan.rate n z := by
  have a : 1 ≤ n^2 := one_le_pow₀ (by omega)
  have b : 6*n^2 ≤ Tally.overhead n := by
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  unfold SourcePlan.rate Tally.rate
  omega

theorem length_weighted {r : ℕ} (m : r ≤ 6*n^2) :
    (((recordOf law w P Q).length + 1 : ℕ) : ℝ) * (r : ℝ) ≤ Rebuilt.limit n c ε := by
  have t : ((recordOf law w P Q).length + 1) * r ≤
      (Rebuilt.search law w P Q).nodes * SourcePlan.spread n (tableZ n ε) := by
    rw [SourcePlan.spread,←mul_assoc]
    apply Nat.mul_le_mul _ m
    rw [tree_length]
    have g := node_charge w.core.big (tableZ n ε)
    apply le_trans _ (Nat.mul_le_mul_left _ g)
    have := leaves_le_nodes (Rebuilt.search law w P Q)
    omega
  have b : (1:ℝ) ≤ BatchVisit.combined n c ε := by
    unfold BatchVisit.combined
    apply le_trans (b := 1 + KnownBoard.cost n c ε) (le_add_of_nonneg_right (by unfold KnownBoard.cost; positivity))
    exact le_add_of_nonneg_right (by unfold BatchVisit.rate NameBoard.budget; positivity)
  have p := Rebuilt.priced law w P Q
  apply le_trans _ (Rebuilt.absorb w)
  apply le_trans _ (le_mul_of_one_le_right (by unfold Tally.limit; positivity) b)
  apply le_trans _ p.2.2
  exact_mod_cast t

theorem length_le :
    ((recordOf law w P Q).length : ℝ) ≤ Rebuilt.limit n c ε := by
  have b := length_weighted law w P Q (r := 1) (by nlinarith [w.core.big])
  rw [Nat.cast_one,mul_one] at b
  exact (Nat.cast_le.mpr (Nat.le_succ _)).trans b

end QIso.Supplement.Trace
