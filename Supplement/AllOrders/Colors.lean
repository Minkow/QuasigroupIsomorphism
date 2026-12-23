import Supplement.AllOrders.Plain

/-!
# Fixed-arity colors at every positive order

The direct comparison uses the same ranked predicate. The conclusion
recovers membership, the stabilizer and rejection on the input tables.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.AllOrders
open Equiv Short Schreier Glue Follow KnownBoard Latin Miller Colors
universe u v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n k l N : ℕ} (D : Cut k) (law : Laws.{0} 40) (P Q : Table (Fin n))
  (a : Fin n × Fin n) (m : Mode)
  {I : Type u} (r : I → ℕ) {C : I → Type v} {A : Type} [Fintype A]

def goal (k : ℕ) (F : Goal (Perm A)) (f h : Tables A r C) :=
  restrict F (sourceRanks r f h k) (targetRanks r f h k)

theorem restricted_card (F : Goal (Perm A)) (f h : Tables A r C)
    (size : Nat.card F.source ≤ 2^l) : Nat.card (goal r k F f h).source ≤ 2^l := by
  have sub : (goal r k F f h).source ≤ F.source := inf_le_left
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective sub)).trans size

structure ColorResult (u : Output A) (F : Goal (Perm A)) (e : A ≃ Fin N)
    (f h : Tables A r C) (l : ℕ) (b : ℝ) : Prop where
  solution : Colors.Specification r f h F e u.state l
  record : Trace.Certificate u.reader u.data
    (¬ ∃ g, F.accepts g ∧ MatchesAll r f h g) b
  paid : (u.count : ℝ) ≤ b

theorem color_result (e : A ≃ Fin N) (f h : Tables A r C)
    {F : Goal (Perm A)} {o : Output A} {b : ℝ} (ar : ∀ i, r i ≤ k)
    (ok : Correct o (goal r k F f h) l b) : ColorResult r o F e f h l b := by
  have sol := Colors.specification r f h F e o.state l ar ok.exact_state ok.short
  exact ⟨sol,ok.record.congr sol.1,ok.paid⟩

def namedTables (x y : Labels (Fin n) k) : Output (Fin n) :=
  D.dispatch (Equiv.refl _) (restrict (Stack.target P Q) x y)
    (Nat.card (Positions (Fin n) k)) fun w room =>
      let cap := ordinary_capacity w.core.big room
      ⟨Colors.answer law w P Q x y cap,Colors.total law w P Q x y cap,
        Trace.recordOf law w P Q,Trace.colored law w P Q x y cap⟩

def coloredTables (f h : Tables (Fin n) r C) : Output (Fin n) :=
  namedTables D law P Q (sourceRanks r f h k) (targetRanks r f h k)

theorem colored_tables (hn : 0 < n) (ar : ∀ i, r i ≤ k) (f h : Tables (Fin n) r C) :
    ColorResult r (coloredTables D law P Q r f h) (Stack.target P Q) (Equiv.refl _)
      f h (Mode.childLimit n) (D.bound n) := by
  apply color_result _ _ _ _ ar
  unfold coloredTables namedTables
  apply Cut.correct _ _ _ _ _ hn (restricted_card r _ f h (table_size P Q hn))
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  intro w room
  let cap := ordinary_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  exact ⟨Colors.exact_answer law w P Q x y cap,
    fun _ _ z => (Colors.short law w P Q x y cap z).2.2,
    Trace.ordinary_all law w room r ar f h P Q,Colors.total_bound law w P Q x y cap⟩

def namedSquares (x y : Labels (Point (Fin n)) k) : Output (Point (Fin n)) :=
  D.dispatch (Mode.tagged n) (restrict (m.goal P Q) x y)
    (Nat.card (Positions (Point (Fin n)) k)) fun w room =>
      let cap := tagged_capacity w.core.big room
      ⟨Tagged.answer law w P Q a m x y cap,Tagged.aggregate law w P Q a m x y cap,
        Trace.latinCode law w P Q a m,Trace.coloredLatin law w P Q a m x y cap⟩

def coloredSquares (f h : Tables (Point (Fin n)) r C) : Output (Point (Fin n)) :=
  namedSquares D law P Q a m (sourceRanks r f h k) (targetRanks r f h k)

theorem colored_squares (ar : ∀ i, r i ≤ k) (f h : Tables (Point (Fin n)) r C) :
    ColorResult r (coloredSquares D law P Q a m r f h) (m.goal P Q) (Mode.tagged n)
      f h (Mode.finalLimit n) (D.bound n) := by
  apply color_result _ _ _ _ ar
  unfold coloredSquares namedSquares
  apply Cut.correct _ _ _ _ _ (Nat.zero_le a.1.val |>.trans_lt a.1.isLt)
    (restricted_card r _ f h (latin_size P Q a m))
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  intro w room
  let cap := tagged_capacity w.core.big room
  let x := sourceRanks r f h k
  let y := targetRanks r f h k
  exact ⟨Tagged.exact_answer law w P Q a m x y cap,
    fun _ _ z => (Tagged.short law w P Q a m x y cap z).2.2,
    Trace.tagged_all law w room r ar a m f h P Q,Tagged.aggregate_bound law w P Q a m x y cap⟩

end QIso.Supplement.AllOrders
