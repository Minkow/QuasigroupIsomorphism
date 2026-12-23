import Quasigroup.AgendaPage

/-! A single simultaneous refresh after growth preserves all regions, including the regions of suspended calls. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}

def renew (inc : H.S ⊆ K.S) (p : Page H) : Page K :=
  ⟨Stage.refresh inc p.mark,p.entry,p.radius⟩

def update (inc : H.S ⊆ K.S) (L : List (Page H)) := L.map (renew inc)

theorem renew_region (inc : H.S ⊆ K.S) (inRange : K.S ⊆ p.region) :
    (renew inc p).region = p.region := Stage.preserves_span inc inRange

theorem renew_good (inc : H.S ⊆ K.S) (inRange : K.S ⊆ p.region) (good : p.Good) :
    (renew inc p).Good := by
  refine ⟨(Stage.refreshed inc p.mark).1,?_,?_⟩
  · rw [renew_region inc inRange]
    exact good.low
  rw [renew_region inc inRange]
  exact good.high

theorem Nested.renewed (h : Nested H L) (inc : H.S ⊆ K.S) (inRange : K.S ⊆ ceiling H L) :
    Nested K (update inc L) ∧ ceiling K (update inc L) = ceiling H L := by
  induction h with
  | nil => exact ⟨.nil,rfl⟩
  | @cons p L h g w ih =>
    have a : K.S ⊆ p.region := inRange
    obtain ⟨t,e⟩ := ih (a.trans w)
    refine ⟨.cons t (renew_good inc a g) ?_,renew_region inc a⟩
    unfold update at e
    rw [renew_region inc a,e]
    exact w

omit [Fintype α] in
theorem refresh_frames (inc : H.S ⊆ K.S) (L : List (Page H)) :
    Stack.Refresh (L.map Page.render) ((update inc L).map Page.render) := by
  induction L with
  | nil => exact .nil
  | cons p L ih =>
    exact .cons ih rfl rfl (logCount_nonneg _) (logCount_mono (Stage.refreshed inc p.mark).2)

def expand (H : Stage P) (A : Finset H.Orbits) : Stage P where
  S := H.spanned A
  present := H.present.mono (H.contains A)
  closed := H.saturated A

theorem included (H : Stage P) (A : Finset H.Orbits) :
    H.S ⊆ (expand H A).S := H.contains _

def enlarged (H : Stage P) (L : List (Page H)) (A : Finset H.Orbits) : Config P :=
  ⟨expand H A,update (included H A) L⟩

theorem gain_eq (H : Stage P) (A : Finset H.Orbits) :
    (expand H A).level-H.level = H.gain A := rfl

end QIso.Agenda

