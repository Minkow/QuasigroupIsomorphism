import Quasigroup.FinestWide

/-! Exact conditions on a member of the first subgroup. The small rows must map to the identity. The tall rows must pass their individual restriction tests. -/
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

theorem step {H Z : Type u} [Group H] [Group Z] (P : Cut.Section G H)
    (Q : Cut.Section H Z) (x : P.domain) :
    x.val ∈ (P.thenCut Q).domain ↔ P.map x ∈ Q.domain :=
  ⟨fun h => P.read Q h,fun h => mem_map.mpr ⟨x,h,rfl⟩⟩

theorem cleared (x : A.cut.domain) : x.val ∈ A.all.domain :=
  (step _ (Cut.Section.family A.row) x).mpr fun _ _ => mem_top _

include room

theorem low_iff (x : A.cut.domain) :
    x.val ∈ (A.large room).domain ↔ ∀ i, (A.model room i).rank < l →
      A.read i (A.cut.map x i) = 1 := by
  classical
  let y : A.all.domain := ⟨x.val,cleared A x⟩
  refine (step A.all (Cut.Section.keep (fun i => ↥(A.R i)) (A.tall room)) y).trans ?_
  refine MonoidHom.mem_ker.trans ?_
  constructor
  · intro h i hi
    have k : i ∈ (A.tall room)ᶜ :=
      Finset.mem_compl.mpr fun r => hi.not_ge (A.height room ⟨i,r⟩)
    exact congrFun h ⟨i,k⟩
  · intro h
    funext j
    exact h j.val (lt_of_not_ge fun r => Finset.mem_compl.mp j.property
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩))

theorem trimmed_iff [Finite G] (x : A.cut.domain) (C : ∀ j, Trim.Choice ((A.toMatrix room).T j)) :
    x.val ∈ ((A.toMatrix room).reduced C).domain ↔
      (∀ i, (A.model room i).rank < l → A.read i (A.cut.map x i) = 1) ∧
      ∀ j : A.tall room, A.read j.val (A.cut.map x j.val) ∈ (C j).S.domain := by
  let M := A.toMatrix room
  let P := Cut.Section.family (fun j => (C j).S)
  rw [← low_iff A room]
  constructor
  · intro h
    have k := M.less C h
    exact ⟨k,fun j => M.cut.read P h j trivial⟩
  · rintro ⟨k,t⟩
    exact (step M.cut P ⟨x.val,k⟩).mpr (fun j _ => t j)

end QIso.RowScan

