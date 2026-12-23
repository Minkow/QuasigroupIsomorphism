import Quasigroup.FollowGuide

/-! On a named edge the only result stored by the child comes from processing the list. The semantic growth constructor is used solely for its proofs. -/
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
variable {I : Type v} {A : Finset H.Orbits} {B : Finset V.stage.Orbits} {a : Ink α}
  (d : Guide H V.stage A B a I)

def guided : View (enlarged H (p::L) A) Q where
  stage := expand V.stage B
  marks := refreshed V.stage B V.marks
  rule := V.rule.meet ((mark H V.stage A B).toGuard.meet a.toGuard)
  sheet := d.extend V.sheet
  exact f := ((V.grow A B (.tint a)).exact f).trans (d.passes V.sheet f).symm
  located := (V.grow A B (.tint a)).located

theorem guided_sub : (V.guided d).live ⊆ V.live := fun _ t => t.1

theorem guided_in (j : H.Arrow V.stage) (u : j.e ∈ V.live)
    (v : A.image j.action = B) (w : j.e ∈ a.accepts) : j.e ∈ (V.guided d).live :=
  ⟨u,(mark_iff j).mpr v,w⟩

def oneGuide (i : H.Orbits) (j : V.stage.Orbits) :
    Guide H V.stage {i} {j} (.free α) Unit where
  src _ := i
  dst _ := j
  list := [()]
  fills := by simp
  labels _ _ _ e _ := mem_singleton.symm.trans (e.trans mem_singleton)

def takeOne (i : H.Orbits) (j : V.stage.Orbits) :=
  V.guided (V.oneGuide i j)

end View

end QIso.Follow

