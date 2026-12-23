import Quasigroup.ProjectiveInput

/-! Pass from distinct projective points back to all codes, without
asking an external theorem to give representatives at duplicate points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    {D : R.Scene h r n} {P : Finset X} {a b c : R.Code h r}

theorem local_line (ha : D.InFlat P a) (hb : D.InFlat P b) (hc : D.InFlat P c) :
    D.joint.Has {a,b} c ↔ D.joint.simpleRank.Has
      {D.joint.dot a ha.1,D.joint.dot b hb.1} (D.joint.dot c hc.1) := by
  rw [simple_has,image_insert,image_singleton,(D.joint.dot_link ha.1).line,
    pair_comm _ b,(D.joint.dot_link hb.1).line,pair_comm,(D.joint.dot_link hc.1).point]

variable (M : LineModel D.joint.simpleRank (D.pointsOn P))

def coordinates (a : R.Code h r) :=
  if h : ¬D.joint.Has ∅ a then M.f (D.joint.dot a h) else 0

theorem coordinates_at (ha : D.InFlat P a) :
    coordinates M a = M.f (D.joint.dot a ha.1) := dif_pos ha.1

theorem coordinates_repr (z : D.joint.Dot) : coordinates M z.repr = M.f z := by
  have h : D.joint.dot z.repr z.live = z := Dot.ext z.exact_label
  rw [coordinates,dif_pos z.live,h]

def expand : D.Model P M.K M.V where
  f := coordinates M
  nz _ h := by rw [coordinates_at M h]; exact M.nz _ (D.at_point h)
  covers v ne := by
    obtain ⟨a,h,k,e⟩ := M.covers v ne
    exact ⟨a.repr,(mem_filter.mp h).2,k,by rwa [coordinates_repr]⟩
  line _ _ _ ha hb hc := by
    rw [coordinates_at M ha,coordinates_at M hb,coordinates_at M hc,local_line ha hb hc]
    exact M.line _ (D.at_point ha) _ (D.at_point hb) _ (D.at_point hc)

theorem model_exists (D : R.Scene h r n) (vy : VeblenYoung.{u})
    (small : P.card ≤ r) (high : 4 ≤ R.r P) :
    ∃ (K : Type) (_ : DivisionRing K) (V : Type) (_ : AddCommGroup V) (_ : Module K V),
      Nonempty (D.Model P K V) := by
  obtain ⟨L⟩ := vy _ _ (D.point_space small high)
  exact ⟨L.K,L.ringK,L.V,L.groupV,L.moduleV,⟨expand L⟩⟩

end QIso.Geometry.Rank.Scene
