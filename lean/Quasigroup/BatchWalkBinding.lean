import Quasigroup.BatchWalkCut

/-! A surviving parameter supplies an actual bijection of image sets. The chosen outside values never enter a read, so the same statement applies to any extension of that bijection. -/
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

namespace Track

def Binds (T : Track G X Y) (g : G) (p : X → α) (q : Y → β) (f : α → β) :=
  ∃ t : Has T.out g, ∀ x, q (T.maps.act g t x) = f (p x)

variable {A : Set α} {B : Set β} (T : Track G ↥A ↥B)

abbrev Reads (g : G) (f : α → β) := T.Binds g Subtype.val Subtype.val f

def outside (f : ↥A ≃ ↥B) (b : α → β) (x : α) : β :=
  if e : x ∈ A then (f ⟨x,e⟩).val else b x

def extent (b : α → β) (g : G) (h : Has T.out g) : α → β :=
  outside (T.maps.act g h) b

theorem reads (b : α → β) (g : G) (h : Has T.out g) : T.Reads g (T.extent b g h) := by
  refine ⟨h,?_⟩
  intro x
  rw [extent,outside,dif_pos x.property]

theorem bij {g : G} {f : α → β} (ok : T.Reads g f) : Set.BijOn f A B := by
  obtain ⟨h,u⟩ := ok
  have value (x : α) (p : x ∈ A) : (T.maps.act g h ⟨x,p⟩).val = f x := u ⟨x,p⟩
  refine ⟨?_,?_,?_⟩
  · intro x p
    rw [←value x p]
    exact (T.maps.act g h ⟨x,p⟩).property
  · intro x p y q e
    have d := (T.maps.act g h).injective (Subtype.ext ((value x p).trans (e.trans (value y q).symm)))
    exact congrArg Subtype.val d
  intro y p
  obtain ⟨x,e⟩ := (T.maps.act g h).surjective ⟨y,p⟩
  exact ⟨x.val,x.property,(u x).symm.trans (congrArg Subtype.val e)⟩

theorem unique {g : G} {f b : α → β} (ok : T.Reads g f) (also : T.Reads g b) :
    Set.EqOn f b A := by
  obtain ⟨t,u⟩ := ok
  obtain ⟨_,v⟩ := also
  exact fun x p => (u ⟨x,p⟩).symm.trans (v ⟨x,p⟩)

end Track
end QIso.BatchWalk

