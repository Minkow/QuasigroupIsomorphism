import Supplement.AllOrders.Threshold
import Supplement.Trace.Conclusion

/-!
# Uncolored tables at every positive order

The table-size arguments apply even in the direct branch. Thus the
generator length never depends on the number of direct candidates.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders
open Equiv Short Schreier Glue Follow KnownBoard Latin Miller
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n k : ℕ} (D : Cut k) (law : Laws.{0} 40) (P Q : Table (Fin n))
  (a : Fin n × Fin n) (m : Mode)

theorem table_size (hn : 0 < n) :
    Nat.card (Stack.target P Q).source ≤ 2^Mode.childLimit n := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact P.size_of_subgroup ((Fintype.card_fin n).le.trans Nat.lt_log2_self.le)
    P.aut (fun _ i => i)

include a in
theorem latin_size : Nat.card (m.goal P Q).source ≤ 2^Mode.finalLimit n :=
  m.log_card (standard n) P a ((Fintype.card_fin n).le.trans Nat.lt_log2_self.le)

def tables : Output (Fin n) :=
  D.dispatch (Equiv.refl _) (Stack.target P Q) 0
    (fun w _ => ⟨Rebuilt.answer law w P Q,Rebuilt.total law w P Q,
      Trace.recordOf law w P Q,Trace.plain law w P Q⟩)

def squares : Output (Point (Fin n)) :=
  D.dispatch (Mode.tagged n) (m.goal P Q) 0
    (fun w _ => ⟨m.solve P Q a (Rebuilt.provider law w),Rebuilt.aggregate law w P Q a m,
      Trace.latinCode law w P Q a m,Trace.plainLatin law w P Q a m⟩)

theorem tables_correct (hn : 0 < n) :
    Correct (tables D law P Q) (Stack.target P Q) (Mode.childLimit n) (D.bound n) := by
  unfold tables
  apply Cut.correct _ _ _ _ _ hn (table_size P Q hn)
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  intro w _
  exact ⟨Rebuilt.answer_exact law w P Q,fun _ _ h => (Rebuilt.short_output law w P Q h).2.2,
    Trace.plain_all law w P Q,Rebuilt.total_bound law w P Q⟩

theorem squares_correct :
    Correct (squares D law P Q a m) (m.goal P Q) (Mode.finalLimit n) (D.bound n) := by
  unfold squares
  apply Cut.correct _ _ _ _ _ (Nat.zero_le a.1.val |>.trans_lt a.1.isLt) (latin_size P Q a m)
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  intro w _
  refine ⟨?_,fun _ _ h => ((Rebuilt.latin law w P Q a m).1.2.1 _ _ h).2.2.2,
    Trace.latin_all law w a m P Q,Rebuilt.aggregate_bound law w P Q a m⟩
  change (m.goal P Q).Matches (m.solve P Q a (Rebuilt.provider law w))
  rw [Mode.solve_eq]
  exact m.exact_answer _ _ _ _ _

end QIso.Supplement.AllOrders
