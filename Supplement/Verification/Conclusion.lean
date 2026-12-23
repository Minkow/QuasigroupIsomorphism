import Supplement.Verification.Uniform
import Supplement.Verification.IntegerCut
import Supplement.AllOrders.Conclusion

/-!
# A counted verifier for structural rejection records

The operation bound includes unsuccessful verification attempts on arbitrary
bit strings. It begins with mathematical tables and the given family of
colors. Obtaining the inputs, arithmetic in the reported operations and
the internal bit complexity of the routines are outside this statement.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Equiv Schreier KnownBoard Latin AllOrders
universe u v w t
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

namespace Verification
variable {n k : ℕ} {A : Type} {o : Output A} {b : ℝ} {P : Prop}

def Counted (m : Meter) (o : Output A) (P : Prop) (b : ℝ) : Prop :=
  ∃ B : ℕ, (B : ℝ) ≤ 2*b ∧ ∀ s : Trace.Bits,
    (finish m s).1 = Trace.verify o.reader s ∧
    ((finish m s).1 = true ↔ s = o.data ∧ P) ∧
    (finish m s).2 ≤ B ∧ ((finish m s).1 = true → (finish m s).2 = B)

theorem Monitor.result {m : Meter} (t : Monitor m o b) (h : Trace.Certificate o.reader o.data P b) :
    Counted m o P b := by
  rw [←t.same]
  exact ⟨t.account.count,t.bound,fun s => ⟨t.account.verdict s,t.account.checked h s⟩⟩

theorem integer_parameter (hn : 0 < n) :
    PrimeCuts.tableZ n Rebuilt.saving = orderCut n (10^12) := by
  have a : Rebuilt.saving = 1/((10^12 : ℕ) : ℝ) := by norm_num [Rebuilt.saving]
  rw [a]
  exact (orderCut_eq hn (by positivity : (0 : ℕ) < 10^12)).symm

variable (D : Cut k) (law : Laws.{0} 40)

structure Evidence (D : Cut k) (law : Laws.{0} 40) (n : ℕ) : Prop where
  plain : ∀ P Q : Table (Fin n),
    Counted (Read.table D law P Q) (tables D law P Q) (¬ ∃ g, P.Iso Q g) (D.bound n)
  tagged : ∀ (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode),
    Counted (Read.square D law P Q a m) (squares D law P Q a m) (¬ ∃ g, m.Rel P Q g) (D.bound n)
  extra : ∀ {I : Type w} (r : I → ℕ) {C : I → Type t}, (∀ i, r i ≤ k) →
    (∀ (P Q : Table (Fin n)) (f h : Colors.Tables (Fin n) r C),
      Counted (Read.coloredTable D law P Q r f h) (coloredTables D law P Q r f h)
        (¬ ∃ g, P.Iso Q g ∧ Colors.MatchesAll r f h g) (D.bound n)) ∧
    (∀ (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)
      (f h : Colors.Tables (Point (Fin n)) r C),
      Counted (Read.coloredSquare D law P Q a m r f h) (coloredSquares D law P Q a m r f h)
        (¬ ∃ g, m.Rel P Q g ∧ Colors.MatchesAll r f h g) (D.bound n))

theorem evidence (hn : 0 < n) : Evidence.{w,t} D law n := by
  constructor
  · intro P Q
    have z := tables_correct D law P Q hn
    exact (table D law P Q hn).result (z.record.congr z.negative)
  · intro P Q a m
    have z := squares_correct D law P Q a m
    exact (square D law P Q a m).result (z.record.congr z.negative)
  intro I r C ar
  constructor
  · intro P Q f h
    exact (coloredTable D law P Q r hn f h).result (colored_tables D law P Q r hn ar f h).record
  intro P Q a m f h
  exact (coloredSquare D law P Q a m r f h).result (colored_squares D law P Q a m r ar f h).record

end Verification

theorem Inputs.withVerificationCounts (h : Inputs.{0}) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    Guarantees.{u,v,w,t} (cutoff k) h.laws n ∧
    Verification.Evidence.{w,t} (cutoff k) h.laws n ∧
    PrimeCuts.tableZ n Rebuilt.saving = Verification.orderCut n (10^12) :=
  ⟨h.allOrders k hn,Verification.evidence _ _ hn,Verification.integer_parameter hn⟩

end QIso.Supplement
