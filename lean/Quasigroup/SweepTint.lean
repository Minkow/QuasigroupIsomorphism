import Quasigroup.SweepIteration
import Quasigroup.FollowRepack

/-! Test the rectangular point colors on the final carrier. These checks apply even if the generated set did not grow. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
namespace Run
variable (D : Run G A B) (P Q : Table α) (m : G → List G → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)
open Geometry Follow
variable {H : Stage P} {K : Stage Q} (a : Ink α)

def fits (a : Ink α) (x : ↥A) (y : ↥B) := a.fit x.val y.val

omit [Fintype α] in
theorem rect : Square (fits (A := A) (B := B) a) :=
  fun _ _ _ _ u v w => a.square u v w

def tint : Run G A B :=
  let d := D.map.test m (fits a)
  ⟨d,D.map.below (s' := d) fun g h => ((D.map.test_correct m _ ok (rect a) g).mp h).choose⟩

theorem reads_tint (f : Perm α) :
    (D.tint m ok a).Reads f ↔ D.Reads f ∧ ∀ x ∈ A, a.fit x (f x) := by
  constructor
  · rintro ⟨g,h,t⟩
    obtain ⟨u,v⟩ := (D.map.test_correct m _ ok (rect a) g).mp h
    have eq : ∀ x : ↥A, (D.map.act g u x).val = f x.val := t
    refine ⟨⟨g,_,eq⟩,fun x i => ?_⟩
    rw [← eq ⟨x,i⟩]
    exact v ⟨x,i⟩
  rintro ⟨⟨g,u,v⟩,h⟩
  have e : Has (D.tint m ok a).out g :=
    (D.map.test_correct m _ ok (rect a) g).mpr
      ⟨u,fun x => by rw [fits,v]; exact h _ x.property⟩
  exact ⟨g,e,v⟩

end Run

end QIso.Sweep

