import Quasigroup.RankRename
import Quasigroup.SceneSelection

/-! Relabel a marked frame and the entire alphabet. The isomorphism
of ranks determines the map on the interior point of every oriented ray. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective
open Geometry Geometry.Rank Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {B : Frame X} {C : Frame Y} {W : World B} {Z : World C}

structure Change (W : World B) (Z : World C) where
  r : B.N.Rename C.N
  first : r.e B.a = C.a
  second : r.e B.b = C.b
  mark : r.e B.c = C.c
  fixed : B.fixed.image r.e = C.fixed
  inputs : W.O.image r.e = Z.O

namespace Change
variable (u : Change W Z)

abbrev e := u.r.e

theorem ref (d : X) : u.e (B.ref d) = C.ref (u.e d) := by
  unfold Frame.ref e
  simp only [← u.first,← u.second,u.r.e.injective.eq_iff]
  split <;> rfl

def marker (d : X) : B.Mark d ≃ C.Mark (u.e d) := Equiv.subtypeEquiv u.e (by
  intro x
  rw [u.r.inside,u.ref])

def label : B.Label ≃ C.Label := Equiv.optionCongr (u.e.sigmaCongr u.marker)

theorem marker_apply (d : X) (m : B.Mark d) : (u.marker d m).val = u.e m.val := rfl
theorem label_zero : u.label none = none := rfl
theorem label_mark (d : X) (m : B.Mark d) :
    u.label (some ⟨d,m⟩) = some ⟨u.e d,u.marker d m⟩ := rfl

theorem supported (l : B.Label) (S : Finset X) :
    B.In S l ↔ C.In (S.image u.e) (u.label l) := by
  rcases l with _|⟨d,m⟩
  · exact Iff.rfl
  change d ∈ S ↔ u.e d ∈ S.image u.e
  exact ⟨mem_image_of_mem u.e,fun e => by
    obtain ⟨x,hx,g⟩ := mem_image.mp e
    exact u.e.injective g ▸ hx⟩

theorem support (l : B.Label) :
    (B.support l).image u.e = C.support (u.label l) := by
  rcases l with _|⟨d,m⟩ <;> simp only [label_zero,label_mark,Frame.support,image_empty,image_singleton]

theorem named (l : B.Label) : B.In W.O l ↔ C.In Z.O (u.label l) := by
  rw [← u.inputs]
  exact u.supported l _

def letters : W.Letter ≃ Z.Letter :=
  W.unpack.trans ((u.label.subtypeEquiv u.named).trans Z.unpack.symm)

theorem letters_val (a : W.Letter) : (u.letters a).val = u.label a.val := rfl

theorem zero : u.letters 0 = 0 := World.Letter.ext rfl

theorem direction (a : W.Letter) :
    World.direction (u.letters a) = (World.direction a).map u.e := by
  rcases a with ⟨_|⟨d,m⟩,h⟩ <;> rfl

include u in
theorem order [Fintype X] [Fintype Y] : B.q = C.q := by
  unfold Frame.q
  have h := Fintype.card_congr (u.marker B.b)
  unfold e at h
  rw [u.second] at h
  rw [h]

end Change
end QIso.Projective
