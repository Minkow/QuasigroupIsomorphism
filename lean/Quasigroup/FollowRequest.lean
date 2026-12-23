import Quasigroup.FollowLocal

/-! A request separates deferred point colors from a constraint on the currently visible points. No condition on extensions beyond those points enters the local test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
omit [Fintype α]
variable {f g r : Perm α} {x y : α}

def rows (H : Stage P) (K : Stage Q) (a : Ink α) : Guard α :=
  ⟨{g | Rows H K a g},fun _ u _ v _ w => Rows.triple u v w⟩

theorem rows_on (H : Stage P) (K : Stage Q) (a : Ink α) :
    (rows H K a).On H.S := by
  intro f g e u
  change Rows H K a f at u
  constructor
  · exact (Set.image_congr (show Set.EqOn f g ↑H.S from e)).symm.trans u.range
  · intro x i y j
    rw [← e x i,← e y j,← e _ (H.closed i j),u.product x i y j]
  intro x i
  rw [← e x i]
  exact u.labels x i

theorem from_arrow (j : H.Arrow K) {a : Ink α} (e : j.e ∈ a.accepts) :
    Rows H K a j.e :=
  ⟨j.carrier,fun x _ y _ => j.iso x y,fun x _ => (a.test _).mp e x⟩

structure Request (S : Finset α) extends Guard α where
  ink : Ink α
  here : Guard α
  inside : here.On S
  split : ∀ f, f ∈ accepts ↔ f ∈ ink.accepts ∧ f ∈ here.accepts

namespace Request
variable {S : Finset α}
def tint (a : Ink α) : Request S where
  toGuard := a.toGuard
  ink := a
  here := .all α
  inside := fun _ _ _ _ => trivial
  split _ := and_iff_left trivial |>.symm

def impose (a : Guard α) (t : a.On S) : Request S where
  toGuard := a
  ink := .free α
  here := a
  inside := t
  split _ := and_iff_right trivial |>.symm

end Request

end QIso.Follow

