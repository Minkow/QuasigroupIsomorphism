import Quasigroup.QuotientScanPair
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Combine an ordered list of representations. Repetitions do not affect the kernel. The numerical bound below counts the actual order. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
namespace Data
variable {I : Type w} (A : I → Data G)

def pack : List I → Data G
  | [] => empty G
  | i::L => pair (A i) (pack L)

theorem packed (L : List I) (x : G) :
    (pack A L).view x = 1 ↔ ∀ i ∈ L, (A i).view x = 1 := by
  induction L with
  | nil =>
    exact iff_of_true rfl (by simp)
  | cons i L ih =>
    rw [pack,intersection,ih]
    simp

theorem packed_len (L : List I) :
    (pack A L).points.length = (L.map fun i => (A i).points.length).sum := by
  induction L with
  | nil => rfl
  | cons i L ih => simp only [pack,lengths,ih,List.map_cons,List.sum_cons]

theorem packed_deg (L : List I) :
    Nat.card (pack A L).X = (L.map fun i => Nat.card (A i).X).sum := by
  induction L with
  | nil => exact no_points
  | cons i L ih => simp only [pack,degrees,ih,List.map_cons,List.sum_cons]

theorem packed_len_le [Fintype I] (L : List I) (n : L.Nodup) :
    (pack A L).points.length ≤ ∑ i, (A i).points.length := by
  classical
  rw [packed_len,←List.sum_toFinset _ n]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem packed_deg_le [Fintype I] (L : List I) (n : L.Nodup) :
    Nat.card (pack A L).X ≤ ∑ i, Nat.card (A i).X := by
  classical
  rw [packed_deg,←List.sum_toFinset _ n]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Data

end QIso.QuotientScan

