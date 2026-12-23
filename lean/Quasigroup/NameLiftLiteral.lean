import Quasigroup.NameLiftInduced

/-! List one source set per name. Pull target rows back along the reference bijection to obtain a second literal list on the same domain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000
variable {b : Range G}

namespace Rows
variable (A : Rows I X) (B : Rows J Y) (e : X ≃ Y)

def back : Rows J X where
  row j := (B.row j).map e.symm.toEmbedding
  inj := by
    intro i j h
    apply B.inj
    ext y
    have q := Finset.ext_iff.mp h (e.symm y)
    simpa only [Finset.mem_map,Equiv.toEmbedding_apply,e.symm.injective.eq_iff,
      exists_eq_right] using q

theorem back_mem (j : J) (x : X) :
    x ∈ (B.back e).row j ↔ e x ∈ B.row j := by
  change x ∈ (B.row j).map e.symm.toEmbedding ↔ _
  rw [Finset.mem_map]
  exact ⟨by rintro ⟨y,h,k⟩; exact e.symm_apply_eq.mp k ▸ h,
    fun h => ⟨_,h,e.symm_apply_apply _⟩⟩

variable [Fintype I]
def list : List (Finset X) := Finset.univ.toList.map A.row

theorem length : A.list.length = Nat.card I := by
  simp [list,Nat.card_eq_fintype_card]

theorem mem [DecidableEq X] (s : Finset X) : s ∈ A.list.toFinset ↔ ∃ i, A.row i = s := by
  simp [list]

end Rows

open scoped Pointwise
namespace Range.Way
variable (F : b.Way X Y) (A : Rows I X) (B : Rows J Y)
    [DecidableEq X] (g : groupOf b.S)

theorem literal (i : I) (j : J) :
    letI := F.action
    g • A.row i = (B.back F.root).row j ↔
      Move (F.map _ (b.ok g)) (A.row i) (B.row j) := by
  letI := F.action
  rw [Finset.smul_finset_def,← Records.maps_iff]
  exact forall_congr' fun x => iff_congr Iff.rfl (by rw [Rows.back_mem,F.apply])

variable [Fintype I] [Fintype J]
theorem aligns_iff :
    letI := F.action
    Records.Maps A.list.toFinset (B.back F.root).list.toFinset g ↔
      A.Preserves B (F.map _ (b.ok g)) := by
  letI := F.action
  constructor
  · intro h
    constructor
    · intro i
      obtain ⟨j,t⟩ := (Rows.mem _ _).mp ((h _).mp ((A.mem _).mpr ⟨i,rfl⟩))
      exact ⟨j,(F.literal A B g i j).mp t.symm⟩
    intro j
    obtain ⟨s,v⟩ := MulAction.surjective g ((B.back F.root).row j)
    have u := (h s).mpr ((Rows.mem _ _).mpr ⟨j,v.symm⟩)
    obtain ⟨i,rfl⟩ := (A.mem _).mp u
    exact ⟨i,(F.literal A B g i j).mp v⟩
  intro h s
  rw [A.mem,Rows.mem]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,u⟩ := h.left i
    exact ⟨j,((F.literal A B g i j).mpr u).symm⟩
  rintro ⟨j,v⟩
  obtain ⟨i,u⟩ := h.right j
  exact ⟨i,MulAction.injective g (((F.literal A B g i j).mpr u).trans v)⟩
end Range.Way

end QIso.NameLift

