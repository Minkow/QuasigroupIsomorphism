import Quasigroup.SliceLiftAligned
import Quasigroup.PrimeCutsPrices

/-! The number of test labels is polynomial in the rank parameter, independently of how many elements are in the projection image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000
variable (P : Parameters c d z L B) (vol : PrimeCuts.volume D ≤ 2^(L*d))
include P vol

theorem rows_le (E : ∀ i, (D i).Answer (rankCut d z)) :
    Fintype.card (rows D E) ≤ L*z := by
  apply P.number
  rw [PrimeCuts.flat_order]
  exact (PrimeCuts.few E).trans (PrimeCuts.dimensions vol)

theorem labels_le (E : ∀ i, (D i).Answer (rankCut d z)) (p : ℕ) :
    Nat.card (Label (primeAt D E) p) ≤ (L*z)^3 + L*z := by
  have n := rows_le P vol E
  exact count_le.trans (Nat.add_le_add (Nat.pow_le_pow_left n 3) n)

theorem restricted_labels {K : Type u} [Group K] (f : K →* G)
    (E : ∀ i, ((ResidualScan.restrict D f) i).Answer (rankCut d z)) (p : ℕ) :
    Nat.card (Label (primeAt (ResidualScan.restrict D f) E) p) ≤ (L*z)^3 + L*z :=
  labels_le P (D := ResidualScan.restrict D f) vol E p

end QIso.SliceLift

