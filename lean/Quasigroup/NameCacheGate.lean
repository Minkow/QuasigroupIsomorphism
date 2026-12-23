import Quasigroup.NameCacheWrite
import Quasigroup.NameLiftLookup

/-! Audit an arbitrary query without a promise. Testing equality of the two finite sets of rows checks both coverage directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameCache
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts
universe u v w t
variable {G : Type u} [Group G] {I J X Y : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 310000

open NameLift
variable [Fintype I] [Fintype J] (A : Rows I X) (B : Rows J Y) (e : X ≃ Y)

def guardRows : Bool :=
  decide ((Finset.univ.image fun i => (A.row i).image e) = Finset.univ.image B.row)

theorem guarded : guardRows A B e = true ↔ A.Preserves B e := by
  rw [guardRows,decide_eq_true_eq]
  constructor
  · intro h
    constructor
    · intro i
      have k : (A.row i).image e ∈ Finset.univ.image B.row :=
        h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      obtain ⟨j,_,r⟩ := Finset.mem_image.mp k
      exact ⟨j,Move.equal.mpr r.symm⟩
    intro j
    have k : B.row j ∈ Finset.univ.image (fun i => (A.row i).image e) :=
      h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨i,_,r⟩ := Finset.mem_image.mp k
    exact ⟨i,Move.equal.mpr r⟩
  intro h
  ext s
  constructor
  · intro k
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp k
    obtain ⟨j,r⟩ := h.left i
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(Move.equal.mp r).symm⟩
  intro k
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp k
  obtain ⟨i,r⟩ := h.right j
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Move.equal.mp r⟩

def prepare : Option (Graph I J) :=
  if h : guardRows A B e = true then some (write (A.decode B e ((guarded A B e).mp h))) else none

theorem accepted (h : A.Preserves B e) :
    prepare A B e = some (write (A.decode B e h)) :=
  dif_pos ((guarded A B e).mpr h)

theorem rejected : prepare A B e = none ↔ ¬ A.Preserves B e := by
  unfold prepare
  split
  · rename_i p
    simp [(guarded A B e).mp p]
  rename_i p
  simp [←guarded,p]
end QIso.NameCache

