import Supplement.Verification.Visits
import Supplement.Verification.Account
import Supplement.Trace.Outer
import Quasigroup.RebuiltPrice

/-!
# Charging the original instrumented program during verification

The instruction and the report come from the same invocation. Each
report contributes its outer fee, inner account and name comparisons.
We charge the source schedule once at the start.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification
open Stack Equiv Short Follow Agenda KnownBoard PrimeCuts
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ}

section
variable {α : Type} [Fintype α] {s : Scale}

def price (p : Rebuilt.Report α s n c ε) := p.fee + p.record.work + p.names

theorem price_sum (L : List (Rebuilt.Report α s n c ε)) :
    (L.map price).sum = (L.map Rebuilt.Report.fee).sum +
      (L.map (fun p => p.record.work)).sum + (L.map Rebuilt.Report.names).sum := by
  induction L with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons,List.sum_cons,ih,price]
    simp only [List.map_cons,List.sum_cons]
    omega

end

variable (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))

def billed : Visit (Rebuilt.Vertex P Q (parameters w.core.ready coeff) n c ε)
    (Answer (Fin n)) := fun x =>
  let D := Rebuilt.instrument law w (Tally.standard w.core.ready) (reference P Q)
    (Follow.root w.core.ready)
    (SourcePlan.plan P (Tally.standard w.core.ready) (Follow.root w.core.ready)).path
  let b := D x
  (b.1,price b.2)

theorem ledger :
    overhead (billed law w P Q) (fuel coeff n) .start =
      Rebuilt.outer law w P Q + Rebuilt.internal law w P Q + Rebuilt.names law w P Q := by
  apply Eq.trans _ (price_sum (Rebuilt.receipts law w P Q))
  unfold Rebuilt.receipts Rebuilt.ledger
  simp only [List.map_map]
  rfl

def plain : Account (Trace.plain law w P Q) :=
  let D := billed law w P Q
  let test : Test (Answer (Fin n)) := fun _ => (false,0)
  let m := fuel coeff n
  ⟨pay (Rebuilt.source w P) (walk D test m .start),
    Rebuilt.source w P + charge D test m .start,
    (tracks_walk D test m .start).pay _⟩

theorem plain_count : (plain law w P Q).count ≤ Rebuilt.padded law w P Q +
    ((Trace.recordOf law w P Q).length + 1) := by
  change Rebuilt.source w P + charge (billed law w P Q)
    (fun _ => (false,0)) (fuel coeff n) .start + 1 ≤ _
  rw [bare_charge,ledger]
  change Rebuilt.source w P + (Rebuilt.outer law w P Q + Rebuilt.internal law w P Q +
    Rebuilt.names law w P Q + (Trace.recordOf law w P Q).length) + 1 ≤ _
  rw [Rebuilt.padded,Rebuilt.total,Rebuilt.baseWork]
  omega

theorem add_bound {b p q r : ℕ} {L : ℝ} (u : b ≤ p+q)
    (i : (p : ℝ)*r ≤ L) (j : (q : ℝ)*r ≤ L) : (b : ℝ)*r ≤ 2*L := by
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u) (Nat.cast_nonneg r)).trans
  rw [Nat.cast_add,add_mul,two_mul]
  exact add_le_add i j

theorem plain_weighted {r : ℕ} (v : r ≤ 6*n^2) :
    ((plain law w P Q).count : ℝ) * r ≤ 2 * Rebuilt.limit n c ε :=
  add_bound (plain_count law w P Q) (Rebuilt.weighted_bound law w P Q v)
    (Trace.length_weighted law w P Q v)

end QIso.Supplement.Verification
