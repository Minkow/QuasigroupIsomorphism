import Supplement.Verification.Ledger
import Supplement.Trace.Colored
import Supplement.Colors.Price

/-!
# Charging terminal color comparisons

Each reached leaf with an uncolored representative contributes one
comparison, its board work and both arrays. Its charge includes the test
even if it rejects all elements, or if the stream fails at that tag.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification
open Equiv Short Follow Agenda KnownBoard
universe v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000
variable {n c : ℕ} {ε : ℝ} {X : Type} [Fintype X] [MulAction (Perm (Fin n)) X]
  {Z : Type v} (law : Laws.{0} c) (w : FibreScale.Ready n c ε) (P Q : Table (Fin n))
  (f h : X → Z) (cap : Nat.card X ≤ NameBoard.limit n ε)

def testLeaf : Test (Colors.Leaf (Colors.script law w P Q)) := fun a =>
  let u := Colors.logEntry law w P Q f h cap a
  (u.1.isNone,1 + (u.2 + 2*Nat.card X))

theorem test_cost :
    ((Colors.leaves law w P Q).map (Prod.snd ∘ testLeaf law w P Q f h cap)).sum =
      Colors.calls law w P Q f h cap + Colors.work law w P Q f h cap := by
  unfold Colors.calls Colors.work Colors.ledger
  induction Colors.leaves law w P Q with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.length_cons,List.map_cons,List.sum_cons]
    simp only [Function.comp_apply,testLeaf]
    omega

def colored : Account (Trace.colored law w P Q f h cap) :=
  let D := retained (billed law w P Q)
  let T := testLeaf law w P Q f h cap
  let m := Stack.fuel coeff n
  ⟨pay (Rebuilt.source w P) (walk D T m .start),
    Rebuilt.source w P + charge D T m .start,
    (tracks_walk D T m .start).pay _⟩

theorem color_count :
    (colored law w P Q f h cap).count ≤ Colors.padded law w P Q f h cap +
      ((Trace.recordOf law w P Q).length + 1) := by
  change Rebuilt.source w P + charge (retained (billed law w P Q))
    (testLeaf law w P Q f h cap) (Stack.fuel coeff n) .start + 1 ≤ _
  rw [retained_charge,ledger]
  change Rebuilt.source w P + (Rebuilt.outer law w P Q + Rebuilt.internal law w P Q +
    Rebuilt.names law w P Q +
    ((Colors.leaves law w P Q).map (Prod.snd ∘ testLeaf law w P Q f h cap)).sum +
    (Trace.recordOf law w P Q).length) + 1 ≤ _
  rw [test_cost,Colors.padded,Colors.total,Colors.base]
  omega

theorem color_weighted {r : ℕ} (v : r ≤ 6*n^2) :
    ((colored law w P Q f h cap).count : ℝ) * r ≤ 2 * Rebuilt.limit n c ε :=
  add_bound (color_count law w P Q f h cap) (Colors.weighted_bound law w P Q f h cap v)
    (Trace.length_weighted law w P Q v)

end QIso.Supplement.Verification
