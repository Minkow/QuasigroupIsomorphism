import Quasigroup.NameBoardShot

/-! The ledger has one amount per attempted individual comparison and per terminal color comparison. It retains failed attempts and charges no query for the outer cardinality check. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G X : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Records

abbrev Amount (n c : ℕ) (ε : ℝ) := {q : ℕ // (q:ℝ) ≤ fee n c ε}

def Shot.amount (s : Shot G n c ε) : Amount n c ε := ⟨s.weight,s.paid⟩

structure Ledger (G : Type u) (n c : ℕ) (ε : ℝ) where
  run : Records.Run G
  bills : List (Amount n c ε)
  count : bills.length = run.comparisons + run.leaves
  inside : run.leaves ≤ run.nodes

namespace Ledger
def empty (G : Type u) (n c : ℕ) (ε : ℝ) : Ledger G n c ε :=
  ⟨rejected G,[],rfl,le_rfl⟩

def leaf (r : G) [Group G] (h : Shot G n c ε) : Ledger G n c ε :=
  ⟨⟨Records.shift r h.state,1,0,1⟩,[h.amount],rfl,le_rfl⟩

def followOne (q : Shot G n c ε) (next : G → List G → Ledger G n c ε) :
    Amount n c ε × Ledger G n c ε :=
  (q.amount,match q.state with
  | none => empty G n c ε
  | some (r,S) => next r S)

theorem followOne_run (q : Shot G n c ε) (next : G → List G → Ledger G n c ε) :
    (followOne q next).2.run = Records.follow q.state (fun r S => (next r S).run) := by
  unfold followOne
  cases q.state with
  | none => rfl
  | some t => rfl

abbrev Entry (G : Type u) (n c : ℕ) (ε : ℝ) := Amount n c ε × Ledger G n c ε

def merge [Group G] (B : List (Entry G n c ε)) : Ledger G n c ε where
  run := collect (B.map fun h => h.2.run)
  bills := B.flatMap fun h => h.1::h.2.bills
  count := by
    simp only [collect]
    induction B with
    | nil => simp
    | cons b B ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.length_cons,
        List.sum_cons,b.2.count]
      omega
  inside := by
    simp only [collect]
    apply le_trans _ (Nat.le_add_left _ _)
    induction B with
    | nil => simp
    | cons b B ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add b.2.inside ih

def weight (r : Ledger G n c ε) := (r.bills.map Subtype.val).sum

theorem paid (r : Ledger G n c ε) :
    (r.weight : ℝ) ≤ (r.run.nodes + r.run.comparisons:ℕ) * fee n c ε := by
  have f : 0 ≤ fee n c ε := by unfold fee; positivity
  have h : r.bills.length ≤ r.run.nodes + r.run.comparisons := by
    rw [r.count,add_comm]
    exact Nat.add_le_add_right r.inside _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) f)
  unfold weight
  induction r.bills with
  | nil => simp
  | cons b B ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm (_ * _)]
    exact add_le_add b.property ih

end Ledger

end QIso.NameBoard

