import Supplement.Colors.Sifts
import Supplement.Colors.Budget
import Quasigroup.RebuiltLimit

/-!
# Charging every color comparison before the union

One ledger entry includes the board's recorded work and two arrays of
color positions. Counting a rejected entry costs the same as counting
a successful one. The tagged merge is reserved separately.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Colors
open Equiv Short Schreier Glue Follow Agenda Geometry KnownBoard PrimeCuts
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def work := ((ledger law w P Q f h cap).map fun u => u.2 + 2*Nat.card X).sum

theorem work_bound :
    (work law w P Q f h cap : ℝ) ≤ (calls law w P Q f h cap : ℝ) * BatchVisit.rate n c ε := by
  unfold work calls ledger
  rw [List.length_map,List.map_map]
  induction leaves law w P Q with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add (arrays w cap (filterLeaf law w P Q f h cap a).paid) ih

def base := Rebuilt.source w P + (Rebuilt.outer law w P Q +
  (calls law w P Q f h cap + sifts law w P Q f h cap))

def total := base law w P Q f h cap + Rebuilt.internal law w P Q +
  (Rebuilt.names law w P Q + work law w P Q f h cap)

def padded := total law w P Q f h cap + Tally.overhead n

theorem base_bound :
    base law w P Q f h cap + Tally.overhead n ≤
      (Rebuilt.search law w P Q).nodes * SourcePlan.rate n (tableZ n ε) := by
  rw [SourcePlan.rate,mul_add,base,add_assoc]
  refine Nat.add_le_add ((Rebuilt.source_le w P).trans (Nat.le_mul_of_pos_left _ (Tally.positive _))) ?_
  rw [Tally.rate,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Rebuilt.counted law w P Q).2.1
    (sifts_and_calls law w P Q f h cap)) (Nat.le_mul_of_pos_left _ (Tally.positive _))

theorem padded_bound : (padded law w P Q f h cap : ℝ) ≤
    ((base law w P Q f h cap + Tally.overhead n : ℕ) : ℝ) * BatchVisit.combined n c ε := by
  obtain ⟨_,_,a,b⟩ := Rebuilt.counted law w P Q
  have t : Rebuilt.outer law w P Q + calls law w P Q f h cap ≤
      base law w P Q f h cap + Tally.overhead n :=
    ((Nat.add_le_add_left (Nat.le_add_right _ _) _).trans (Nat.le_add_left _ _)).trans
      (Nat.le_add_right _ _)
  have p := a.trans ((Nat.le_add_right _ _).trans t)
  have i := b.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr p)
    (by unfold KnownBoard.cost; positivity))
  have j := add_le_add (Rebuilt.names_paid law w P Q) (work_bound law w P Q f h cap)
  rw [←add_mul,←Nat.cast_add,←Nat.cast_add] at j
  have k := j.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr t)
    (by unfold BatchVisit.rate NameBoard.budget; positivity))
  rw [padded,total,add_right_comm _ (Rebuilt.names _ _ _ _ + _) _,
    add_right_comm (base _ _ _ _ _ _ _),Nat.cast_add,Nat.cast_add (base _ _ _ _ _ _ _ + _),
    BatchVisit.combined,mul_add,mul_add,mul_one]
  exact add_le_add (add_le_add le_rfl i) k

theorem weighted_bound {r : ℕ} (p : r ≤ 6*n^2) :
    (padded law w P Q f h cap : ℝ)*r ≤ Rebuilt.limit n c ε := by
  have a : (base law w P Q f h cap + Tally.overhead n)*r ≤
      (Rebuilt.search law w P Q).nodes*SourcePlan.spread n (tableZ n ε) := by
    rw [SourcePlan.spread,←mul_assoc]
    exact Nat.mul_le_mul (base_bound law w P Q f h cap) p
  have v : ((base law w P Q f h cap + Tally.overhead n : ℕ) : ℝ)*r ≤ Tally.limit n ε :=
    (show _ ≤ ((Rebuilt.search law w P Q).nodes:ℝ)*SourcePlan.spread n (tableZ n ε) by
      exact_mod_cast a).trans (Rebuilt.priced law w P Q).2.2
  refine (mul_le_mul_of_nonneg_right (padded_bound law w P Q f h cap) (by positivity)).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right v (BatchVisit.positive _ _ _)).trans (Rebuilt.absorb w)

theorem total_bound : (total law w P Q f h cap : ℝ) ≤ Rebuilt.limit n c ε := by
  have t := weighted_bound law w P Q f h cap (r := 1) (by nlinarith [w.core.big])
  rw [Nat.cast_one,mul_one] at t
  exact (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans t

end QIso.Supplement.Colors
