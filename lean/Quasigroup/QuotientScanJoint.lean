import Quasigroup.QuotientScanAmbient
import Quasigroup.RowScanGate

/-! Retain the kernel equation along with the two directions of the test for the trimmed subgroup. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
variable (A : QuasiCut G p d l) (room : needed c d ≤ l^2)

variable [Finite G] (wide : 19 ≤ l) (T : ∀ i, Gate (A.R i))

include room wide

theorem joint (small : ∀ i, (A.model room i).rank < l → ∀ y, (T i).test y = true ↔ y = 1)
    (large : ∀ i, l ≤ (A.model room i).rank → ∃ C : Trim.Choice (A.model room i),
      ∀ y, (T i).test y = true ↔ y ∈ C.S.domain) :
    ∃ B : WideCut G p d l, B.cut.ambient = A.all.ambient ∧ ∀ x : A.cut.domain,
      (∀ i, (T i).test (A.read i (A.cut.map x i)) = true) ↔ x.val ∈ B.cut.domain := by
  choose C matchC using fun j : A.tall room => large j.val (A.height room j)
  let B : WideCut G p d l :=
    ⟨A.toMatrix room,C,A.below room,(A.enclose room).1,(A.enclose room).2,wide⟩
  refine ⟨B,unchanged A room C,fun x => Iff.trans ?_ (trimmed_iff A room x C).symm⟩
  constructor
  · intro h
    exact ⟨fun i k => (small i k _).mp (h i),fun j => (matchC j _).mp (h j.val)⟩
  · rintro ⟨h,k⟩ i
    by_cases r : (A.model room i).rank < l
    · exact (small i r _).mpr (h i r)
    let j : A.tall room := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt r⟩⟩
    exact (matchC j _).mpr (k j)


end QIso.QuotientScan

