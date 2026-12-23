import Quasigroup.AgendaNext

/-! A finite schedule for the source is independent of the second table. Every maximal source computation reaches the entire table. -/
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
open Geometry.Stage
variable {b : Setup α n z s} {k : ℕ}

inductive Route (n z : ℕ) {P : Table α} : Config P → Type (u+1)
  | done {C : Config P} (last : C.Clear) : Route n z C
  | more {C D : Config P} {k : ℕ} (job : Event n z C D k) (tail : Route n z D) :
      Route n z C

namespace Route

theorem exists_below (b : Setup α n z s) (h : C.Proper s)
    (t : ℕ) (time : (C.state h).budget < t) : Nonempty (Route n z C) := by
  induction t generalizing C with
  | zero => exact (not_lt.mpr (C.state h).nonneg (by simpa using time)).elim
  | succ t ih =>
    by_cases last : C.Clear
    · exact ⟨.done last⟩
    obtain ⟨D,k,⟨e⟩⟩ := progress b h last
    have r := (e.paid b h).step
    have t' : (D.state (r.proper h)).budget < t := by
      rw [Nat.cast_succ] at time
      linarith [r.pay h,r.nonneg]
    obtain ⟨q⟩ := ih (r.proper h) t'
    exact ⟨.more e q⟩

theorem exists_of (b : Setup α n z s) (h : C.Proper s) : Nonempty (Route n z C) :=
  exists_below b h _ (Nat.lt_floor_add_one _ |>.trans_eq (Nat.cast_succ _).symm)

def choose (b : Setup α n z s) (h : C.Proper s) : Route n z C :=
  Classical.choice (exists_of b h)

def length : {C : Config P} → Route n z C → ℕ
  | _,.done _ => 0
  | _,.more _ q => length q + 1

def width : {C : Config P} → Route n z C → ℕ
  | _,.done _ => 1
  | _,.more (k := k) _ q => k * width q

theorem cost (b : Setup α n z s) (h : C.Proper s) (r : Route n z C) :
    0 < r.width ∧ Real.logb 2 r.width + r.length ≤ (C.state h).budget := by
  induction r with
  | done => exact ⟨one_pos,by simpa [width,length] using (Config.state _ h).nonneg⟩
  | @more C D k e q ih =>
    have d := e.paid b h
    obtain ⟨w,j⟩ := ih (d.step.proper h)
    refine ⟨Nat.mul_pos d.slots w,?_⟩
    rw [width,length,Nat.cast_succ,logCount_mul d.slots w]
    linarith [d.step.pay h]

end Route

end QIso.Agenda

