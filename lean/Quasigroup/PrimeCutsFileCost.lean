import Quasigroup.PrimeCutsReaderKeys

/-! Account for the stored list itself in any permutation of the input order. Duplicate labels are harmless for answers and are excluded from the size estimate. -/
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
variable {order : List I} (all : ∀ i, i ∈ order) (unique : order.Nodup)

def fileKeys (D : I → Input G) (F : File D) := (F.map (fun e => e.2.keys.length)).sum
def fileReads (D : I → Input G) [∀ i, DecidableEq (D i).V] (F : File D) (x : G) :=
  (F.map (fun e => Sims.reads e.2.points e.2.keys ((D e.1).view x))).sum

include all unique

theorem sum_file (f : I → ℕ) : (order.map f).sum = ∑ i, f i := by
  have h : order.toFinset = (Finset.univ : Finset I) :=
    Finset.ext fun i => by simp [all i]
  rw [←List.sum_toFinset f unique,h]

include vol

theorem file_size :
    fileKeys D (compile D order (basisData D b) S) ≤ a*2^a := by
  rw [fileKeys,compile,List.map_map,sum_file all unique]
  exact table_storage b S vol

theorem file_query (x : G) :
    fileReads D (compile D order (basisData D b) S) x ≤ a*(2*(a*2^a)+1) := by
  rw [fileReads,compile,List.map_map,sum_file all unique]
  exact local_reads b S vol x

omit [∀ i, DecidableEq (D i).V] in
theorem file_order (positive : ∀ i, 0 < (D i).d) : order.length ≤ a := by
  apply le_trans _ (dimensions vol)
  have h := sum_file all unique (fun _ => 1)
  have u : order.length = ∑ _i : I, (1:ℕ) := by simpa using h
  rw [u]
  exact Finset.sum_le_sum fun i _ => positive i

end QIso.PrimeCuts

