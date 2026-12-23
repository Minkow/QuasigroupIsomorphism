import Quasigroup.SourcePlanBranch

/-! Every call inspects the current stack. The integer fuel decreases for every event, by the original stack potential. No route or future event is supplied as input. -/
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

inductive Head (n z : ℕ) (C : Config P) where
  | stop (h : C.Clear)
  | next (a : Action n z C)

def advance (b : Setup α n z s) (C : Config P) (log : Book C.pages)
    (h : C.Proper s) : Head n z C := by
  obtain ⟨H,_|⟨p,L⟩⟩ := C
  · by_cases ok : H.S.card = Fintype.card α
    · exact .stop ⟨rfl,eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,ok])⟩
    exact .next (attach log (Event.start H (fun e => ok (e ▸ card_univ))))
  let a := step b L (Book.first log) h
  exact .next (attach log a.event)

def walk (b : Setup α n z s) (C : Config P) (log : Book C.pages)
    (h : C.Proper s) (t : ℕ) (budget : (C.state h).budget < t) :
    {r : Route n z C // r.length < t} := by
  induction t generalizing C with
  | zero => exact (not_lt.mpr (C.state h).nonneg (by simpa using budget)).elim
  | succ t ih =>
    cases advance b C log h with
    | stop v => exact ⟨.done v,Nat.zero_lt_succ _⟩
    | next a =>
      have g := (a.event.paid b h).step
      have time : (a.next.state (g.proper h)).budget < t := by
        rw [Nat.cast_succ] at budget
        linarith [g.pay h,g.nonneg]
      let u := ih a.next a.records (g.proper h) time
      exact ⟨.more a.event u.val,Nat.succ_lt_succ u.property⟩

end QIso.SourcePlan

