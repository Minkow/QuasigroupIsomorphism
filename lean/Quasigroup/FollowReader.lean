import Quasigroup.FollowTarget

/-! Read the target layouts before any point images are chosen. One list works for every solution still live in the parent. -/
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

def pool (z : ℕ) := Parameters.pool (univ : Finset ↥V.localTarget) (depth z) (bound z)

abbrev Layouts (c : ReadyFor (H.scope p.mark) V.localStage z) :=
  c.data.Output V.localTarget Synthetic.veblenYoung

def charts : List (V.Layouts c) :=
  (V.pool z).toList.filterMap (W.U.read c.data)

theorem charts_cap :
    (V.charts W c).length ≤ (V.pool z).card :=
  (List.length_filterMap_le _ _).trans_eq (length_toList _)

theorem lists {d : (H.scope p.mark).Arrow V.localStage}
    (target : (H.localMark p.mark).image d.action = V.localTarget) :
    (V.charts W c).length ≤ tickets n z ∧
    ∃ Z ∈ V.charts W c, W.U.Readout Z d.e := by
  obtain ⟨m,Z,t,h⟩ := W.cover V.localStage d
  rw [target] at m
  refine ⟨(V.charts_cap W c).trans m,?_⟩
  obtain ⟨Y,e,q⟩ := Layout.matches_choice t
  have a : ∃ (j : Parameters.Ticket ↥((H.localMark p.mark).image d.action))
      (Z : c.data.Output ((H.localMark p.mark).image d.action) Synthetic.veblenYoung),
      j ∈ Parameters.pool univ (depth z) (bound z) ∧
        W.U.read c.data j = some Z ∧ W.U.Readout Z d.e := ⟨_,Y,h,e,q⟩
  rw [target] at a
  obtain ⟨l,M,i,b,r⟩ := a
  exact ⟨M,List.mem_filterMap.mpr ⟨l,mem_toList.mpr i,b⟩,r⟩

end View

end QIso.Follow

