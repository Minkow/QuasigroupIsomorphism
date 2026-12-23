import Quasigroup.QuotientScanJoint

/-! Independent choices on tall rows suffice. Conversely the resulting wide subgroup has exactly the conjunction of the row predicates as its test on the first subgroup. -/
set_option autoImplicit false
namespace QIso.RowScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open Finest
variable {G : Type u} [Group G] {p d l c : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 870000
variable (A : QuasiCut G p d l) (room : needed c d ≤ l^2)

variable [Finite G] (wide : 19 ≤ l) (T : ∀ i, Gate (A.R i))

include room wide

theorem join (small : ∀ i, (A.model room i).rank < l → ∀ y, (T i).test y = true ↔ y = 1)
    (large : ∀ i, l ≤ (A.model room i).rank → ∃ C : Trim.Choice (A.model room i),
      ∀ y, (T i).test y = true ↔ y ∈ C.S.domain) :
    ∃ B : WideCut G p d l, ∀ x : A.cut.domain,
      (∀ i, (T i).test (A.read i (A.cut.map x i)) = true) ↔ x.val ∈ B.cut.domain := by
  obtain ⟨B,_,h⟩ := QuotientScan.joint A room wide T small large
  exact ⟨B,h⟩

end QIso.RowScan

