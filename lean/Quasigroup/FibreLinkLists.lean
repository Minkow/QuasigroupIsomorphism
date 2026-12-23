import Quasigroup.FibreLinkRecords
import Quasigroup.BatchSliceGrid

/-! Transporting the set of formal records is exactly simultaneous coverage. Multiplicities and the choice of anchors do not change the two coverage conditions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLink
open Glue Active Equiv Short Schreier Records
universe u
variable {I J H G : Type u} [Group H] [Group G]
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17300
namespace Matrix
variable [Finite I] [Finite J] {R : Matrix G I J} (a : R.Anchors)

def left (I J : Type u) [Finite I] : List (I ⊕ J) := (BatchSlice.list I).map Sum.inl
def right (I J : Type u) [Finite J] : List (I ⊕ J) := (BatchSlice.list J).map Sum.inr

theorem lengths : (left I J).length = Nat.card I ∧ (right I J).length = Nat.card J := by
  simp only [left,right,List.length_map,BatchSlice.size,and_self]

theorem family (g : G) :
    a.relation.family (left I J) (right I J) g ↔ R.covers g := by
  constructor
  · rintro ⟨h,k⟩
    constructor
    · intro i
      obtain ⟨y,hy,r⟩ := h (.inl i) (List.mem_map.mpr ⟨_,BatchSlice.present _,rfl⟩)
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      exact ⟨j,(a.cross i j g).mp r⟩
    intro j
    obtain ⟨x,hx,r⟩ := k (.inr j) (List.mem_map.mpr ⟨_,BatchSlice.present _,rfl⟩)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨i,(a.cross i j g).mp r⟩
  rintro ⟨h,k⟩
  constructor
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,e⟩ := h i
    exact ⟨.inr j,List.mem_map.mpr ⟨_,BatchSlice.present _,rfl⟩,(a.cross i j g).mpr e⟩
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨i,e⟩ := k j
  exact ⟨.inl i,List.mem_map.mpr ⟨_,BatchSlice.present _,rfl⟩,(a.cross i j g).mpr e⟩

end Matrix
end QIso.FibreLink

