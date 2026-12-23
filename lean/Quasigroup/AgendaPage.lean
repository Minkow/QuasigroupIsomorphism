import Quasigroup.LocatedCount
import Quasigroup.StackTable

/-! A nested stack of actual orbit marks. Each frame remembers the size of its original generated table, even when the mark changes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}

structure Page (H : Stage P) where
  mark : Finset H.Orbits
  entry : ℝ
  radius : ℝ

namespace Page
variable (p : Page H)

def fresh (H : Stage P) (A : Finset H.Orbits) : Page H :=
  ⟨A,H.level,H.gain A⟩

def replace (A : Finset H.Orbits) : Page H :=
  ⟨A,p.entry,p.radius⟩

def region := H.spanned p.mark

def render : Stack.Frame := ⟨p.entry,p.radius,Real.logb 2 p.mark.card⟩

structure Good : Prop where
  clean : H.root ∉ p.mark
  low : 3*p.radius ≤ 4*(Real.logb 2 p.region.card-p.entry)
  high : Real.logb 2 p.region.card-p.entry ≤ p.radius

theorem launch {A : Finset H.Orbits} (ok : H.root ∉ A) :
    (fresh H A).Good := by
  refine ⟨ok,?_,le_rfl⟩
  change 3 * H.gain A ≤ 4 * H.gain A
  linarith [H.gain_nonneg A]

theorem waiting (ok : p.Good) (pending : 2*(H.level-p.entry) < p.radius)
    (r : 1 ≤ p.radius) : p.mark.Nonempty := by
  by_contra nh
  have h := not_nonempty_iff_eq_empty.mp nh
  have a := ok.low
  rw [region,h,H.empty] at a
  unfold Stage.level at pending
  linarith

theorem price_bound (ok : p.Good) (started : p.entry ≤ H.level) :
    Real.logb 2 (Fintype.card (H.scope p.mark).Orbits) ≤ p.radius := by
  apply (H.scope_log _).trans
  unfold Stage.gain
  have h := ok.high
  unfold region at h
  unfold Stage.level at started
  linarith

end Page

def ceiling (H : Stage P) : List (Page H) → Finset α
  | [] => univ
  | p::_ => p.region

inductive Nested (H : Stage P) : List (Page H) → Prop
  | nil : Nested H []
  | cons {p : Page H} {L} (tail : Nested H L) (good : p.Good)
      (within : p.region ⊆ ceiling H L) : Nested H (p::L)

structure Config (P : Table α) where
  stage : Stage P
  pages : List (Page stage)

namespace Config
variable (C : Config P)

def frames := C.pages.map Page.render

def Clear := C.pages = [] ∧ C.stage.S = univ

structure Proper (s : Stack.Scale) (C : Config P) : Prop where
  nested : Nested C.stage C.pages
  valid : Stack.Valid s C.stage.level C.frames
  bounded : C.stage.level ≤ s.d

def state (h : C.Proper s) : Stack.State s :=
  ⟨C.stage.level,C.frames,⟨logCount_nonneg _,h.bounded⟩,h.valid⟩

end Config

end QIso.Agenda

