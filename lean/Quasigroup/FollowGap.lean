import Quasigroup.FollowLocation

/-! A failed source probe is replayed at the fixed target mark. The generated-table test for descent is evaluated on the source. -/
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

variable (F : Drop p z)

def smallerTargets (u : V.localStage.Slow z) :=
  F.F.candidates V.localTarget V.localStage.root (Stage.data u).third

theorem smaller_cover (u : V.localStage.Slow z)
    {j : H.Arrow V.stage} {d : (H.scope p.mark).Arrow V.localStage} (t : V.Tracks j d) :
    (V.smallerTargets F u).card ≤ p.tuples F.F.args.card ∧
    F.F.smaller.image d.action ∈ V.smallerTargets F u := by
  have c := F.cover V.localStage d
  rw [t.1] at c
  exact c

def gap : Fork V (revise p L F.small) (p.tuples F.F.args.card) :=
  if u : V.localStage.Slow z then
    Fork.indexed V _ (V.smallerTargets F u) (fun B => V.retag F.small (V.up B))
      (fun _ _ g h => ((V.retag_iff _ _ g).mp h).1)
      (by
        intro g h
        obtain ⟨j,d,rfl,t⟩ := V.nested h
        obtain ⟨m,c⟩ := V.smaller_cover F u t
        exact ⟨m,_,c,(V.retag_iff _ _ _).mpr ⟨h,(mark_iff j).mpr (t.up_eq _)⟩⟩)
  else Fork.nil fun _ h => by
    obtain ⟨_,d,_,_⟩ := V.nested h
    exact u (d.slow F.r)

end View

end QIso.Follow

