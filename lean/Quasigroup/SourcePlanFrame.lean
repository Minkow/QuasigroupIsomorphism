import Quasigroup.SourcePlanNeutral

/-! Each page remembers the two integral sizes at creation. Refresh and replacement change neither size. -/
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

structure Frame (p : Page H) where
  start : ℕ
  finish : ℕ
  lower : 0 < start
  upper : 0 < finish
  entry : p.entry = Real.logb 2 start
  radius : p.radius = Real.logb 2 finish - Real.logb 2 start

def Frame.fresh (H : Stage P) (A : Finset H.Orbits) : Frame (Page.fresh H A) :=
  ⟨H.S.card,(H.spanned A).card,H.positive,
    H.positive.trans_le (card_le_card (H.contains A)),rfl,rfl⟩

def Frame.replace (r : Frame p) (A : Finset H.Orbits) : Frame (p.replace A) :=
  ⟨r.start,r.finish,r.lower,r.upper,r.entry,r.radius⟩

def Frame.renew (r : Frame p) (inc : H.S ⊆ K.S) : Frame (Agenda.renew inc p) :=
  ⟨r.start,r.finish,r.lower,r.upper,r.entry,r.radius⟩

inductive Book {H : Stage P} : List (Page H) → Type u
  | nil : Book []
  | cons {p : Page H} {L : List (Page H)} (r : Frame p) (rest : Book L) : Book (p::L)

def Book.refresh (inc : H.S ⊆ K.S) : {L : List (Page H)} → Book L → Book (update inc L)
  | _,.nil => .nil
  | _,.cons r t => .cons (r.renew inc) (refresh inc t)

def Book.first (log : Book (p::L)) : Frame p := by
  cases log with
  | cons r _ => exact r

def Book.rest (log : Book (p::L)) : Book L := by
  cases log with
  | cons _ t => exact t

end QIso.SourcePlan

