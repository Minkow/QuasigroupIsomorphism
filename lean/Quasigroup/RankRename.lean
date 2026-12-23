import Quasigroup.SimpleDirections

/-! Rank transport is used both on the input and on the full set
of labels. All images here are images of finite sets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {R : Rank X} {N : Rank Y}

structure Rename (R : Rank X) (N : Rank Y) where
  e : X ≃ Y
  rank : ∀ S, R.r S = N.r (S.image e)

namespace Rename
variable (u : R.Rename N)

def symm : N.Rename R where
  e := u.e.symm
  rank S := by rw [u.rank,image_image]; simp

theorem has (S : Finset X) (x : X) : R.Has S x ↔ N.Has (S.image u.e) (u.e x) := by
  rw [Has,Has,u.rank,u.rank S,image_insert]

theorem tr_pair (x y : X) : R.Has {x} y ↔ N.Has {u.e x} (u.e y) := by
  rw [u.has,image_singleton]

theorem live (x : X) : ¬R.Has ∅ x ↔ ¬N.Has ∅ (u.e x) := by rw [u.has,image_empty]

theorem inside (x y z : X) : R.Interior ∅ x y z ↔ N.Interior ∅ (u.e x) (u.e y) (u.e z) := by
  have line : R.Has {x,y} z ↔ N.Has {u.e x,u.e y} (u.e z) := by
    rw [u.has,image_insert,image_singleton]
  exact ⟨fun h => ⟨line.mp h.on,mt (u.tr_pair _ _).mpr h.first,mt (u.tr_pair _ _).mpr h.second⟩,
    fun h => ⟨line.mpr h.on,mt (u.tr_pair _ _).mp h.first,mt (u.tr_pair _ _).mp h.second⟩⟩

theorem send_list (l : List X) : (l.map u.e).toFinset = l.toFinset.image u.e := by
  ext x
  simp

theorem free (S : Finset X) (l : List X) :
    R.Adds S l ↔ N.Adds (S.image u.e) (l.map u.e) := by
  rw [Adds,Adds,u.rank,u.rank S,image_union,u.send_list,List.length_map]

def cut (S : Finset X) : (R.cut S).Rename (N.cut (S.image u.e)) where
  e := u.e
  rank T := by
    apply Nat.add_right_cancel (m := N.r (S.image u.e))
    rw [cut_rank,← u.rank S,cut_rank,u.rank,image_union]

theorem preserves {S T : Finset X} : R.Spans S T ↔ N.Spans (S.image u.e) (T.image u.e) := by
  rw [spans_iff,spans_iff,u.rank,u.rank S,image_union]

theorem linked (S : Finset X) (x y : X) :
    R.Link S x y ↔ N.Link (S.image u.e) (u.e x) (u.e y) := by
  have e (a b : X) : R.Has (insert a S) b ↔ N.Has (insert (u.e a) (S.image u.e)) (u.e b) := by
    rw [u.has,image_insert]
  exact ⟨fun h => ⟨(e _ _).mp h.xy,(e _ _).mp h.yx⟩,
    fun h => ⟨(e _ _).mpr h.xy,(e _ _).mpr h.yx⟩⟩

theorem relabel (S : Finset X) (x : X) :
    u.e '' R.direction S x = N.direction (S.image u.e) (u.e x) := by
  ext y
  obtain ⟨z,rfl⟩ := u.e.surjective y
  rw [u.e.image_eq_preimage,Set.mem_preimage,u.e.symm_apply_apply]
  change R.Has (insert x S) z ↔ _
  rw [u.has,image_insert]
  rfl

theorem origin (x : X) : u.e '' R.direction ∅ x = N.direction ∅ (u.e x) := by
  rw [u.relabel,image_empty]

end Rename
end QIso.Geometry.Rank
