import Quasigroup.FollowFork

/-! An ambient solution restricts to the particular local source and target tables computed from the current top marks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
namespace View
variable {g : Perm α}
variable (V : View (pos H (p::L)) Q)

abbrev localStage := V.stage.scope V.top
abbrev localTarget := V.stage.localMark V.top

def up (B : Finset V.localStage.Orbits) :=
  B.image (V.stage.includeScope V.top).name

def Tracks (j : H.Arrow V.stage) (d : (H.scope p.mark).Arrow V.localStage) :=
  (H.localMark p.mark).image d.action = V.localTarget ∧
  (∀ i, (V.stage.includeScope V.top).name (d.action i) =
    j.action ((H.includeScope p.mark).name i)) ∧
  ∀ x, (d.e x).val = j.e x.val

theorem located_top (j : H.Arrow V.stage) (t : p.mark.image j.action = V.top) :
    ∃ d, V.Tracks j d := by
  suffices ∀ B : Finset V.stage.Orbits, p.mark.image j.action = B →
      ∃ d : (H.scope p.mark).Arrow (V.stage.scope B),
        (H.localMark p.mark).image d.action = V.stage.localMark B ∧
        (∀ i, (V.stage.includeScope B).name (d.action i) =
          j.action ((H.includeScope p.mark).name i)) ∧
        ∀ x, (d.e x).val = j.e x.val from this V.top t
  rintro B rfl
  exact ⟨j.restrictScope _,j.local_target _,j.ambient _,fun _ => rfl⟩

theorem nested (h : g ∈ V.live) :
    ∃ (j : H.Arrow V.stage) (d : (H.scope p.mark).Arrow V.localStage),
      j.e = g ∧ V.Tracks j d := by
  obtain ⟨j,e,t,_⟩ := V.locate h
  obtain ⟨d,m⟩ := V.located_top j t
  exact ⟨j,d,e,m⟩

theorem Tracks.up_eq {V : View (pos H (p::L)) Q} {j : H.Arrow V.stage}
    {d : (H.scope p.mark).Arrow V.localStage} (v : V.Tracks j d)
    (T : Finset (H.scope p.mark).Orbits) :
    (p.lift T).image j.action = V.up (T.image d.action) := by
  rw [Page.lift,up,image_image,image_image]
  exact congrArg (fun f => T.image f) (funext fun i => (v.2.1 i).symm)

end View

end QIso.Follow

