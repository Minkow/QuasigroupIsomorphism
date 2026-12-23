import Quasigroup.DirectionChange
import Quasigroup.ArithmeticChange
import Quasigroup.SelectionChange

/-! A rank isomorphism on the original contracted component carries
the coordinate system, for the corresponding frame. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Rename
open Finset Code Projective
universe u
variable {X Y : Type u} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    {R : Rank X} {N : Rank Y} (u : R.Rename N) {h r n s p m C : ℕ}
    {D : R.Scene h r n} (E : N.Scene h r n) (A : D.Seeds)

def seeds : E.Seeds where
  fixed := A.fixed.image (u.pointMap D E).e
  roots := (image_mono _ A.roots).trans_eq (u.roots D E)
  size := card_image_le.trans A.size
  free := ((u.pointMap D E).rank A.fixed).symm.trans A.free
  a := (u.pointMap D E).e A.a
  b := (u.pointMap D E).e A.b
  c := (u.pointMap D E).e A.c
  first := mem_image_of_mem _ A.first
  second := mem_image_of_mem _ A.second
  mark := ((u.pointMap D E).inside _ _ _).mp A.mark

variable (vy : VeblenYoung.{u}) (wide : 10 ≤ r) (space : 400*s+10 ≤ n) (hs : 2 ≤ s)

def change : Change (A.world vy wide) ((u.seeds E A).world vy wide) where
  r := u.pointMap D E
  first := rfl
  second := rfl
  mark := rfl
  fixed := rfl
  inputs := u.roots D E

def rules : Words.Iso (A.law vy wide space hs) ((u.seeds E A).law vy wide space hs) :=
  (u.change E A vy wide).words (A.room vy wide space) ((u.seeds E A).room vy wide space) hs

theorem name_map (x : (A.world vy wide).Letter) :
    (A.rayName vy wide x).map (u.jointMap D E).sets =
    (u.seeds E A).rayName vy wide ((u.change E A vy wide).letters x) := by
  rw [Scene.Seeds.rayName,Scene.Seeds.rayName,(u.change E A vy wide).direction,
    Option.map_map,Option.map_map]
  rfl

include vy wide in
theorem character (dvd : p ∣ A.frame.q) : p ∣ (u.seeds E A).frame.q := by
  rwa [← (u.change E A vy wide).order]

variable (hp : p.Prime) (dvd : p ∣ A.frame.q)
    (H : Words.Selection (A.alphabet vy wide space hs hp dvd)
      (A.rayName vy wide) R.active D.label m C)
    (K : Words.Selection ((u.seeds E A).alphabet vy wide space hs hp (u.character E A vy wide dvd))
      ((u.seeds E A).rayName vy wide) N.active E.label m C)

theorem transport :
    let q := u.rules E A vy wide space hs
    let v := q.e H.origin
    ∃ f : H.V ≃+ K.V, q.Carries H.T K.T f ∧
      H.selected.image u.e = K.T.taken ((u.seeds E A).rayName vy wide) N.active E.label v ∧
      H.labels.Preserves (K.T.marking
        ((u.seeds E A).alphabet vy wide space hs hp (u.character E A vy wide dvd))
        K.capacity ((u.seeds E A).rayName vy wide) v) f.toEquiv :=
  H.carry K (u.rules E A vy wide space hs) u.e (u.jointMap D E).sets
    u.active_eq (u.labels D E) (u.name_map E A vy wide)

end QIso.Geometry.Rank.Rename
