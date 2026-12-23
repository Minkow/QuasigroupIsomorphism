import Quasigroup.SparseRotationLabel

/-! Sort each occupied rotation once. Resolve ties by the residue. The tag records a sorted rotation precisely when it has a unique occurrence. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

abbrev Entry (R : Type u) (Z : Type v) := (Label R Z) ×ₗ R

def frame (W : Bag R Z) (a : R) : Entry R Z := toLex (label W a,a)

def options (W : Bag R Z) := (support W).image (frame W)

def winner (T : Finset (Entry R Z)) : Entry R Z :=
  if h : T.Nonempty then T.min' h else toLex ([],0)

def output (T : Finset (Entry R Z)) : Option (Label R Z) × R :=
  let w := ofLex (winner T)
  let u := decide (∀ t ∈ T, (ofLex t).1 = w.1 → (ofLex t).2 = w.2)
  (if u then some w.1 else none,w.2)

def code (W : Bag R Z) := output (options W)

def time (W : Bag R Z) := (code W).2

def tag (W : Bag R Z) := (code W).1

def Present (W : Bag R Z) := (support W).Nonempty

theorem options_bound (W : Bag R Z) : (options W).card ≤ W.card :=
  Finset.card_image_le.trans (support_bound _)

theorem win {W : Bag R Z} (h : Present W) : winner (options W) ∈ options W :=
  let m : (options W).Nonempty := Finset.Nonempty.image h (frame W)
  by rw [winner,dif_pos m]; exact Finset.min'_mem _ _

theorem chosen {W : Bag R Z} (h : Present W) :
    time W ∈ support W ∧ winner (options W) = frame W (time W) := by
  obtain ⟨a,m,v⟩ := Finset.mem_image.mp (win h)
  have e : time W = a := by
    change (ofLex (winner (options W))).2 = a
    rw [←v]
    rfl
  rw [e]
  exact ⟨m,v.symm⟩

end QIso.SparseRotation

