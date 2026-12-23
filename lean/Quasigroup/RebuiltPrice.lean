import Quasigroup.RebuiltAnswer
import Quasigroup.RebuiltLimit

/-! Charge the full source schedule once. Include the cost of every ordinary comparison and every attempted name refinement in the driver, with spare room for the compression on three tagged sorts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Stack Geometry Agenda Equiv Follow KnownBoard PrimeCuts
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (P Q : Table (Fin n))
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000

def baseWork := source w P + (outer law w P Q + sifts law w P Q)

def total := baseWork law w P Q + internal law w P Q + names law w P Q

def padded := total law w P Q + Tally.overhead n

theorem base_bound :
    baseWork law w P Q + Tally.overhead n ≤ (search law w P Q).nodes*SourcePlan.rate n (tableZ n ε) := by
  have u : 1 ≤ n := le_trans (by decide : 1 ≤ 2) w.core.big
  rw [SourcePlan.rate,mul_add,baseWork,add_assoc]
  refine Nat.add_le_add ((source_le w P).trans (Nat.le_mul_of_pos_left _ (Tally.positive _))) ?_
  rw [Tally.rate,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (counted law w P Q).2.1
    ((sifts_bound law w P Q).trans (Nat.mul_le_mul_left _ (Tally.pre u))))
      (Nat.le_mul_of_pos_left _ (Tally.positive _))

theorem padded_bound : (padded law w P Q : ℝ) ≤
    ((baseWork law w P Q + Tally.overhead n : ℕ) : ℝ) * BatchVisit.combined n c ε := by
  obtain ⟨_,_,h,v⟩ := counted law w P Q
  have u : outer law w P Q ≤ baseWork law w P Q + Tally.overhead n :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ _)
  have p := h.trans u
  have i := v.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p)
    (by unfold KnownBoard.cost; positivity))
  have j := (names_paid law w P Q).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr u) (by unfold BatchVisit.rate NameBoard.budget; positivity))
  rw [padded,total,add_right_comm _ (names _ _ _ _) _,add_right_comm (baseWork _ _ _ _),
    Nat.cast_add,Nat.cast_add (baseWork _ _ _ _ + _),BatchVisit.combined,mul_add,mul_add,mul_one]
  exact add_le_add (add_le_add le_rfl i) j

theorem weighted_bound {r : ℕ} (p : r ≤ 6*n^2) :
    (padded law w P Q : ℝ)*r ≤ limit n c ε := by
  have a : (baseWork law w P Q + Tally.overhead n)*r ≤
      (search law w P Q).nodes*SourcePlan.spread n (tableZ n ε) := by
    rw [SourcePlan.spread,←mul_assoc]
    exact Nat.mul_le_mul (base_bound law w P Q) p
  have v : ((baseWork law w P Q + Tally.overhead n : ℕ) : ℝ)*r ≤ Tally.limit n ε :=
    (show _ ≤ ((search law w P Q).nodes:ℝ)*SourcePlan.spread n (tableZ n ε) by
      exact_mod_cast a).trans (priced law w P Q).2.2
  refine (mul_le_mul_of_nonneg_right (padded_bound law w P Q) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right v (BatchVisit.positive _ _ _)).trans (absorb w)

theorem total_bound : (total law w P Q : ℝ) ≤ limit n c ε := by
  have a := weighted_bound law w P Q (r := 1) (by nlinarith [w.core.big])
  rw [Nat.cast_one,mul_one] at a
  exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans a

end QIso.Rebuilt

