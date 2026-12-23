import Quasigroup.NameCacheWrite
import Quasigroup.NameRoundsClasses

/-! Fix a requested output and one operand. There is exactly one completion for each slot. Only the product slot needs an inverse column lookup. -/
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
open NameLift NameBoard NameRounds Geometry Outline
variable {α V : Type u} [Fintype α] {P : Table α} (A : Profile P V) (j : ℕ)

def complete (P : Table α) (x : α) (s : Slot) (y : α) : α :=
  match s with
  | .product => (freeze (P.L y)).symm x
  | .first => P.mul x y
  | .second => P.mul y x

theorem unique_completion (x : α) (s : Slot) (y z : α) :
    Slot.eval P s y z = x ↔ z = complete P x s y := by
  cases s with
  | product =>
    rw [complete,freeze_eq]
    exact (P.L y).apply_eq_iff_eq_symm_apply
  | first => exact (P.Rgt y).symm_apply_eq
  | second => exact (P.L y).symm_apply_eq

def stamp (x : α) (v : Slot × α) : Code (relation A j) :=
  (v.1,label A j v.2,label A j (complete P x v.1 v.2))

def marks (x : α) : Finset (Code (relation A j)) :=
  if x ∈ A.H.S then ∅ else Finset.univ.image (stamp A j x)

theorem occurs (x : α) (w : Code (relation A j)) :
    w ∈ marks A j x ↔ w ∈ observe P ↑A.H.S (relation A j) x := by
  obtain ⟨s,i,k⟩ := w
  unfold marks
  split
  · rename_i r
    exact iff_of_false (Finset.notMem_empty _) (fun h => h.1 r)
  rename_i o
  constructor
  · intro h
    obtain ⟨⟨a,y⟩,_,e⟩ := Finset.mem_image.mp h
    rcases Prod.mk.inj e with ⟨rfl,f⟩
    exact ⟨o,y,_,(Prod.mk.inj f).1,(Prod.mk.inj f).2,(unique_completion _ _ _ _).mpr rfl⟩
  rintro ⟨_,y,z,h,k',e⟩
  refine Finset.mem_image.mpr ⟨(s,y),Finset.mem_univ _,?_⟩
  exact Prod.ext rfl (Prod.ext h ((congrArg (label A j) ((unique_completion x s y z).mp e).symm).trans k'))

theorem mark_count (x : α) : (marks A j x).card ≤ 3 * Fintype.card α := by
  unfold marks
  split
  · simp
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_prod,←Nat.card_eq_fintype_card,slots]
end QIso.NameCache

