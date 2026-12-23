import Quasigroup.SourcePlanThreshold

/-! The configuration for the gap step is built from the integer comparison. The old real test occurs only in the verification of the event index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

structure Action (n z : ℕ) (C : Config P) where
  next : Config P
  slots : ℕ
  event : Event n z C next slots
  records : Book next.pages

def revision (L : List (Page H)) (r : Frame p) (t : Book L) (F : Drop p z) (n : ℕ) :
    Action n z (pos H (p::L)) := by
  letI : Decidable (r.keep F.small) := Nat.decLe _ _
  by_cases u : r.keep F.small
  · refine ⟨pos H (p.replace F.small::L),p.tuples F.F.args.card,?_,.cons (r.replace _) t⟩
    have e := Event.gap (n := n) p L F
    rw [revise,if_pos ((r.three _).mp u)] at e
    exact e
  refine ⟨pos H (Page.fresh H F.small::p::L),p.tuples F.F.args.card,?_,
    .cons (Frame.fresh _ _) (.cons r t)⟩
  have e := Event.gap (n := n) p L F
  rw [revise,if_neg (mt (r.three _).mpr u)] at e
  exact e

def saved (e : Event n z C D k) (t : Book D.pages) : Action n z C :=
  ⟨D,k,e,t⟩

def attach (t : Book C.pages) (e : Event n z C D k) : Action n z C := by
  cases e with
  | start H ne => exact saved (Event.start H ne) (.cons (Frame.fresh _ _) .nil)
  | pop p L h => exact saved (Event.pop p L h) (Book.rest t)
  | single p L i h f =>
    exact saved (Event.single p L i h f) (t.refresh (included _ _))
  | rapid p L T h =>
    exact saved (Event.rapid p L T h) (t.refresh (included _ _))
  | gap p L F =>
    exact revision L (Book.first t) (Book.rest t) F n
  | pair p L W x y h =>
    exact saved (Event.pair p L W x y h) (t.refresh (included _ _))
  | joint p L W h =>
    exact saved (Event.joint p L W h) (t.refresh (included _ _))

end QIso.SourcePlan

