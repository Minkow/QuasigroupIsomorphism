import Quasigroup.FollowAdvance
import Quasigroup.FollowRetain

/-! The only information needed to locate the next generated table is the current known table and one target mark for each suspended call. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}

def images (L : List (Page H)) (j : H.Arrow K) :=
  L.map fun p => p.mark.image j.action

structure View (C : Config P) (Q : Table α) where
  stage : Stage Q
  marks : List (Finset stage.Orbits)
  rule : Guard α
  sheet : Sheet C.stage stage
  exact : ∀ g, g ∈ rule.accepts ↔ sheet.permits g
  located : ∀ g ∈ rule.accepts, ∃ j : C.stage.Arrow stage, j.e = g ∧ images C.pages j = marks

namespace View
omit [Fintype α]

def live (V : View C Q) := V.rule.accepts

theorem closed (V : View C Q) : Consistency.Closed V.live := V.rule.closed

theorem sound (V : View C Q) {g : Perm α} (h : g ∈ V.live) : P.Iso Q g := by
  obtain ⟨j,rfl,_⟩ := V.located g h
  exact j.iso

def top (V : View C Q) := V.marks.headD ∅

theorem top_eq (V : View (pos H (p::L)) Q) {j : H.Arrow V.stage}
    (e : images (p::L) j = V.marks) : p.mark.image j.action = V.top := by
  rw [top,← e]
  rfl

theorem tail_eq (V : View (pos H (p::L)) Q) {j : H.Arrow V.stage}
    (e : images (p::L) j = V.marks) : images L j = V.marks.tail := by
  rw [← e]
  rfl

theorem locate (V : View (pos H (p::L)) Q) {g : Perm α} (h : g ∈ V.live) :
    ∃ j : H.Arrow V.stage, j.e = g ∧ p.mark.image j.action = V.top ∧ images L j = V.marks.tail := by
  obtain ⟨j,t,b⟩ := V.located g h
  exact ⟨j,t,V.top_eq b,V.tail_eq b⟩

theorem count (V : View (pos H (p::L)) Q) {g : Perm α} (h : g ∈ V.live) :
    V.top.card = p.mark.card := by
  obtain ⟨j,_,a,_⟩ := V.locate h
  rw [← a,card_image_of_injective _ j.action.injective]

end View

end QIso.Follow

