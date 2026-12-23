import Quasigroup.BatchWalkAccess
import Quasigroup.NameLiftLookup

/-! Passing a single equality board identifies the two quotient sets. The finite row representation works with distinct source and target types and does not select arbitrary representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

abbrev Image (p : X → α) := ↥(Set.range p)

def mark (p : X → α) (x : X) : Image p := ⟨p x,x,rfl⟩
theorem all (p : X → α) (z : Image p) : ∃ x, mark p x = z := by
  obtain ⟨y,x,rfl⟩ := z
  exact ⟨x,rfl⟩

def Same (p : X → α) (q : Y → β) (e : X ≃ Y) : Prop :=
  ∀ x y, p x = p y ↔ q (e x) = q (e y)

variable [Fintype X] [Fintype Y] (p : X → α) (q : Y → β) (e : X ≃ Y)

def fibres (p : X → α) : Rows (Image p) X where
  row i := Finset.univ.filter (fun x => p x = i.val)
  inj := by
    intro i j h
    obtain ⟨x,rfl⟩ := all p i
    apply Subtype.ext
    have u := (Finset.ext_iff.mp h x).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩)
    exact (Finset.mem_filter.mp u).2

theorem tagged (m : Same p q e) (x : X) :
    Move e ((fibres p).row (mark p x)) ((fibres q).row (mark q (e x))) := by
  intro y
  simpa [fibres,mark] using m y x

theorem preserved (m : Same p q e) : (fibres p).Preserves (fibres q) e := by
  constructor
  · intro a
    obtain ⟨x,rfl⟩ := all p a
    exact ⟨_,tagged p q e m x⟩
  intro b
  obtain ⟨y,rfl⟩ := all q b
  obtain ⟨x,rfl⟩ := e.surjective y
  exact ⟨_,tagged p q e m x⟩

def down (m : Same p q e) : Image p ≃ Image q :=
  NameCache.freeze ((fibres p).decode (fibres q) e (preserved p q e m))

theorem down_mark (m : Same p q e) (x : X) : down p q e m (mark p x) = mark q (e x) := by
  rw [down,NameCache.freeze_eq]
  exact Rows.identity _ _ _ _ _ _ (tagged p q e m x)
end QIso.BatchWalk

