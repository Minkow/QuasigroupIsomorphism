import Quasigroup.PointCodeAppend
import Quasigroup.FollowUpdate

/-! Ordinary naming, changing a mark and restarting a list of names preserve the same fixed source data. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PointCode
open Equiv Carry AxisLift Geometry Follow
universe u v w t
variable {α : Type u} {l : List Axis.{u}} {a : Axis.{u}}
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000

open Agenda Finset
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
  {d : Data α l} {b : ℝ}
variable (V : View (pos H (p::L)) Q)

theorem Saved.retain {o : Sheet H K} (c : Saved o d b) (i : Ink α) (p : Prop)
    (t : ∀ x ∈ H.S, ∀ y ∈ K.S, i.fit x y ↔ p) :
    Saved (o.retain i p t) d b := by
  apply c.same
  change (if p then o.data else Sheet.reject H.S).read.accepts ⊆ _
  split
  · exact Set.Subset.rfl
  intro x h
  simp [Pack.read,Sheet.reject,Reads,Raw] at h

theorem retagged (ok : Saved V.sheet d b) (A : Finset H.Orbits)
    (B : Finset V.stage.Orbits) : Saved (V.retag A B).sheet d b := by
  have t := Saved.retain ok _ _ (V.mark_on_old A B)
  have cast_ok {C D : Config P} (r : Guard α) (e : C = D)
      (U : View D Q) (i : U.rule = r) (w : Saved U.sheet d b) :
      Saved (Eq.ndrec (motive := fun X => (Z : View X Q) → Z.rule = r →
        {Z : View C Q // Z.rule = r}) (fun Z q => ⟨Z,q⟩) e U i).val.sheet d b := by
    subst D
    exact w
  unfold View.retag View.switched
  dsimp only
  by_cases q : 3*p.radius ≤ 4*H.gain A
  · rw [dif_pos q]
    exact cast_ok (C := revise p L A) _ (if_pos q) (V.exchange A B) rfl t
  rw [dif_neg q]
  exact cast_ok (C := revise p L A) _ (if_neg q) (V.lower A B) rfl t


theorem guided (ambient : Fintype.card α ≤ n) (posk : 0 < k)
    (s : Saved V.sheet d ((k:ℝ)*Real.logb 2 n))
    {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
    (g : Guide H V.stage A B a I) :
    Saved (V.guided g).sheet d ((k:ℝ)*Real.logb 2 n) :=
  s.named ambient posk (V.read_previous g) (V.byGuide g)

end QIso.PointCode

