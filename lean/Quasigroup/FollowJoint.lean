import Quasigroup.FollowApply

/-! One child per decoded layout. Each child imposes the joint transport condition on the enlarged known table, with existential auxiliary coordinates. -/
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
open Geometry.ZScale
variable (W : Chart p n z) (c : ReadyFor (H.scope p.mark) V.localStage z)

variable (tight : Stage.BoundedBlocks W.U)

def adjoin (Z : V.Layouts c) : View (enlarged H (p::L) W.picked) Q where
  stage := expand V.stage (V.up Z.names)
  marks := refreshed V.stage (V.up Z.names) V.marks
  rule := V.rule.meet ((mark H V.stage W.picked (V.up Z.names)).toGuard.meet
    (V.command W c Z).toGuard)
  sheet := V.compare W c Z tight
  exact g := ((V.grow W.picked (V.up Z.names) (V.command W c Z)).exact g).trans
    (V.compare_exact W c Z tight g).symm
  located := (V.grow W.picked (V.up Z.names) (V.command W c Z)).located

theorem adjoin_live (Z : V.Layouts c)
    {j : H.Arrow V.stage} {d : (H.scope p.mark).Arrow V.localStage}
    (old : j.e ∈ V.live) (t : V.Tracks j d) (m : W.U.Readout Z d.e) :
    j.e ∈ (V.adjoin W c tight Z).live := by
  apply V.grow_in W.picked (V.up Z.names) (V.command W c Z) j old
  · rw [Chart.picked,Stage.whole_ticket,t.up_eq,m.names (j := d.action) (fun _ => rfl)]
  exact m.in_guard _ _ t.2.2

theorem prepared (v : g ∈ V.live) {z : ℕ} (r : (H.scope p.mark).Slow z) :
    ReadyFor (H.scope p.mark) V.localStage z := by
  obtain ⟨_,d,_,_⟩ := V.nested v
  exact ReadyFor.given r d

def joint : Fork V (enlarged H (p::L) W.picked) (tickets n z) :=
  if a : ReadyFor (H.scope p.mark) V.localStage z then
    Fork.cap V _ ((V.charts W a).map (V.adjoin W a tight))
      (by
        intro X m
        obtain ⟨Z,_,rfl⟩ := List.mem_map.mp m
        exact V.grow_sub W.picked (V.up Z.names) (V.command W a Z))
      (by
        intro g h
        obtain ⟨j,d,rfl,t⟩ := V.nested h
        obtain ⟨few,Z,m,u⟩ := V.lists W a t.1
        exact ⟨by rwa [List.length_map],_,List.mem_map_of_mem m,V.adjoin_live W a tight Z h t u⟩)
  else Fork.nil fun _ v => a (V.prepared v W.r)

end View

end QIso.Follow

