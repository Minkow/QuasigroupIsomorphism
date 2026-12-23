import Quasigroup.FollowCommit

/-! Neither pushing nor replacing the current mark adds any matrix coordinates. -/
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
open Carry
variable {l : List Axis.{u}} {b : ℝ}

theorem retagged (ok : Certified V.sheet l b) (A : Finset H.Orbits)
    (B : Finset V.stage.Orbits) : Certified (V.retag A B).sheet l b := by
  have t := ok.retain _ _ (V.mark_on_old A B)
  have cast_ok {C D : Config P} (r : Guard α) (e : C = D)
      (U : View D Q) (i : U.rule = r) (w : Certified U.sheet l b) :
      Certified (Eq.ndrec (motive := fun X => (Z : View X Q) → Z.rule = r →
        {Z : View C Q // Z.rule = r}) (fun Z q => ⟨Z,q⟩) e U i).val.sheet l b := by
    subst D
    exact w
  unfold retag switched
  dsimp only
  by_cases q : 3*p.radius ≤ 4*H.gain A
  · rw [dif_pos q]
    exact cast_ok (C := revise p L A) _ (if_pos q) (V.exchange A B) rfl t
  rw [dif_neg q]
  exact cast_ok (C := revise p L A) _ (if_neg q) (V.lower A B) rfl t

end View

end QIso.Follow

