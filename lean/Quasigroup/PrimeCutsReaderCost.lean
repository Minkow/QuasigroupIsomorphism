import Quasigroup.PrimeCutsList

/-! One sum over the actual vector-space dimensions bounds storage and the list reads for each query. The number of zero-dimensional input rows is not a dimension bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
variable {I : Type u} [Fintype I] {D : I → Input G}
    [∀ i, DecidableEq (D i).V] {q : ℕ}
    (b : ∀ i, (D i).Basis) (S : ∀ i, List (D i).X)
    (vol : volume D ≤ 2^a)

def slotsAt (D : I → Input G) (i : I) := (D i).d * (D i).p^(D i).d

def localFile (i : I) := (D i).load ((D i).vectors (b i)) (S i)

include vol

omit [∀ i, DecidableEq (D i).V] in
theorem total_slots : ∑ i, slotsAt D i ≤ a * 2^a := by
  apply le_trans _ (Nat.mul_le_mul_right (2^a) (dimensions vol))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ((one D i).trans vol)

omit [∀ i, DecidableEq (D i).V] in
theorem local_slots (i : I) : slotsAt D i ≤ a * 2^a :=
  Nat.mul_le_mul (dimension vol i) ((one D i).trans vol)

theorem table_storage : ∑ i, (localFile b S i).keys.length ≤ a*2^a := by
  refine le_trans (Finset.sum_le_sum ?_) (total_slots vol)
  intro i _
  rw [localFile,Input.load_basis]
  exact (D i).packed_keys (b i) (S i)

theorem local_reads (x : G) : (∑ i, Sims.reads ((D i).vectors (b i))
    (localFile b S i).keys ((D i).view x)) ≤ a*(2*(a*2^a)+1) := by
  apply le_trans _ (Nat.mul_le_mul_right _ (dimensions vol))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [localFile,Input.load_basis]
  exact ((D i).packed_reads (b i) (S i) ((D i).view x)).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (local_slots vol i)) _))

theorem build_all (short : ∀ i, (S i).length ≤ q) :
    let m := a * 2^a
    (∑ i, Sims.volume ((D i).vectors (b i)) (S i) (slotsAt D i) []) ≤
      m*(q+2*m*(m+1)) := by
  dsimp only
  apply le_trans _ (Nat.mul_le_mul_right _ (total_slots vol))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have t := local_slots vol i
  exact ((D i).build_price (b i) (S i)).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add (short i) (Nat.mul_le_mul (Nat.mul_le_mul_left _ t) (Nat.succ_le_succ t))))

end QIso.PrimeCuts

