import Quasigroup.FollowView
import Quasigroup.SweepSeed

/-! The initial split guesses one target point. Pushing all outside orbits and popping the top frame do not change the solution set. -/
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

def seed (P Q : Table α) (x y : α) : View (initial P x) Q where
  stage := first Q y
  marks := []
  rule := (Guard.tables P Q).meet (Guard.point x y)
  sheet := Sweep.boot P Q x y
  exact g := (Sweep.boot_iff P Q x y g).symm
  located := by
    intro w h
    have e : w x = y := h.2
    subst y
    exact ⟨starts h.1 x,rfl,rfl⟩

theorem seed_iff (P Q : Table α) (x y : α) :
    g ∈ (seed P Q x y).live ↔ P.Iso Q g ∧ g x = y := Iff.rfl

theorem seed_union (P Q : Table α) (x : α) :
    P.Iso Q g ↔ ∃ y : α, g ∈ (seed P Q x y).live :=
  ⟨fun h => ⟨g x,h,rfl⟩,by rintro ⟨_,h⟩; exact h.1⟩

theorem outside_image (j : H.Arrow K) : (allOutside H).image j.action = allOutside K := by
  rw [allOutside,allOutside,image_erase j.action.injective,j.zero]
  simp

def start (V : View (pos H []) Q) : View (beginCall H) Q where
  stage := V.stage
  marks := [allOutside V.stage]
  rule := V.rule
  sheet := V.sheet
  exact := V.exact
  located := by
    intro w h
    obtain ⟨j,b,_⟩ := V.located w h
    exact ⟨j,b,congrArg (fun x => [x]) (outside_image j)⟩

def pop (V : View (pos H (p::L)) Q) : View (pos H L) Q where
  stage := V.stage
  marks := V.marks.tail
  rule := V.rule
  sheet := V.sheet
  exact := V.exact
  located := by
    intro w h
    obtain ⟨j,b,_,r⟩ := V.locate h
    exact ⟨j,b,r⟩

end View

end QIso.Follow

