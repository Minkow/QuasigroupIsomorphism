import Quasigroup.RowScanConditions

/-! Before trimming, the ordinary kernels of the chosen representatives already have the correct intersection. All low coordinates are killed and the high embeddings are injective. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000

theorem ambient_iff (P : Cut.Section G H) (x : P.domain) :
    x.val ∈ P.ambient ↔ P.map x = 1 := by
  exact (mem_map_iff_mem P.domain.subtype_injective).trans MonoidHom.mem_ker

variable (A : QuasiCut G p d l) (room : needed c d ≤ l^2)

theorem all_iff (x : A.cut.domain) :
    x.val ∈ A.all.ambient ↔ ∀ i, A.read i (A.cut.map x i) = 1 := by
  let y : A.all.domain := ⟨x.val,cleared A x⟩
  exact (ambient_iff A.all y).trans funext_iff

include room in
theorem unchanged [Finite G] (C : ∀ i, Trim.Choice ((A.toMatrix room).T i)) :
    ((A.toMatrix room).reduced C).ambient = A.all.ambient := by
  rw [Cut.Section.ambient,MatrixCut.unchanged]
  change (A.large room).ambient = _
  rw [Cut.Section.ambient,QuasiCut.large,Cut.Section.preserve _ _ (Cut.Section.keep_full _ _).1]

end QIso.QuotientScan

