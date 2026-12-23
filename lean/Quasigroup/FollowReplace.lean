import Quasigroup.FollowColor

/-! Use the source radius test on both stacks. A descent retains the old mark, while a replacement discards only its stack entry. -/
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

variable (V : View (pos H (p::L)) Q) (A : Finset H.Orbits) (B : Finset V.stage.Orbits)

theorem mark_on_old : ∀ x ∈ H.S, ∀ y ∈ V.stage.S,
    (mark H V.stage A B).fit x y ↔ (H.root ∈ A ↔ V.stage.root ∈ B) := by
  intro x hx y hy
  change (H.index x ∈ A ↔ V.stage.index y ∈ B) ↔ _
  rw [(H.root_iff x).mpr hx,(V.stage.root_iff y).mpr hy]

def tagged : Sheet H V.stage :=
  V.sheet.retain (mark H V.stage A B) _ (V.mark_on_old A B)

theorem tagged_exact (f : Perm α) :
    f ∈ (V.rule.meet (mark H V.stage A B).toGuard).accepts ↔ (V.tagged A B).permits f := by
  rw [tagged,Sheet.retain_iff,← V.exact]
  rfl

def exchange : View (pos H (p.replace A::L)) Q where
  stage := V.stage
  marks := B :: V.marks.tail
  rule := V.rule.meet (mark H V.stage A B).toGuard
  sheet := V.tagged A B
  exact := V.tagged_exact A B
  located := by
    intro w u
    obtain ⟨j,rfl,_,v⟩ := V.locate u.1
    exact ⟨j,rfl,congrArg₂ List.cons ((mark_iff j).mp u.2) v⟩

def lower : View (pos H (Page.fresh H A::p::L)) Q where
  stage := V.stage
  marks := B :: V.marks
  rule := V.rule.meet (mark H V.stage A B).toGuard
  sheet := V.tagged A B
  exact := V.tagged_exact A B
  located := by
    intro w u
    obtain ⟨j,rfl,v⟩ := V.located w u.1
    exact ⟨j,rfl,congrArg₂ List.cons ((mark_iff j).mp u.2) v⟩

def switched : {W : View (revise p L A) Q // W.rule = V.rule.meet (mark H V.stage A B).toGuard} := by
  have castView {D : Config P} (e : revise p L A = D) (U : View D Q)
      (t : U.rule = V.rule.meet (mark H V.stage A B).toGuard) :
      {W : View (revise p L A) Q // W.rule = V.rule.meet (mark H V.stage A B).toGuard} := by
    subst D
    exact ⟨U,t⟩
  by_cases test : 3*p.radius ≤ 4*H.gain A
  · exact castView (D := pos H (p.replace A::L)) (if_pos test) (V.exchange A B) rfl
  exact castView (D := pos H (Page.fresh H A::p::L)) (if_neg test) (V.lower A B) rfl

def retag := (V.switched A B).val

theorem retag_iff (w : Perm α) :
    w ∈ (V.retag A B).live ↔ w ∈ V.live ∧ w ∈ (mark H V.stage A B).accepts := by
  rw [live,retag,(V.switched A B).property]
  rfl

end View

end QIso.Follow

