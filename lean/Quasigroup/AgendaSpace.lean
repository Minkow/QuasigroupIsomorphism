import Quasigroup.AgendaRoute

/-! The same agenda bounds the auxiliary spaces retained by joint extensions. Discarded layouts contribute zero. -/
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

namespace Event

def keeps : {C D : Config P} → {k : ℕ} → Event n z C D k → ℕ
  | _,_,_,.joint _ _ _ _ => 1
  | _,_,_,_ => 0

def retained : {C D : Config P} → {k : ℕ} → Event n z C D k → ℝ
  | _,_,_,.joint _ _ W _ => Entropy.Window.logOrder W.U.selected.V
  | _,_,_,_ => 0

def fieldBits : {C D : Config P} → {k : ℕ} → Event n z C D k → ℝ
  | _,_,_,.joint _ _ W _ => Real.logb 2 W.U.prime
  | _,_,_,_ => 0

theorem account (b : Setup α n z s) (h : C.Proper s) (e : Event n z C D k) :
    e.retained ≤ 2*(D.stage.level-C.stage.level) ∧
    e.keeps * (s.d/(2*s.z)) ≤ D.stage.level-C.stage.level ∧
    e.fieldBits ≤ e.keeps * (25*s.z) := by
  have le : 0 ≤ D.stage.level-C.stage.level :=
    sub_nonneg.mpr (((e.paid b h).step.move.progress h.valid h.bounded).2.1)
  cases e with
  | @joint H p L W small =>
    change _ ≤ 2 * H.gain W.picked ∧ _ ≤ H.gain W.picked ∧ _
    rw [W.gain,b.d_eq,b.z_eq]
    simp only [keeps,retained,fieldBits,Nat.cast_one,one_mul]
    exact ⟨W.space,W.growth,W.field⟩
  | _ =>
    simp only [keeps,retained,fieldBits,Nat.cast_zero,zero_mul]
    exact ⟨mul_nonneg (by norm_num) le,le,le_rfl⟩

end Event

namespace Route

def total (v : {C D : Config P} → {k : ℕ} → Event n z C D k → ℝ) :
    {C : Config P} → Route n z C → ℝ
  | _,.done _ => 0
  | _,.more e q => v e + total v q

def retained (r : Route n z C) := total (fun e => e.retained) r
def kept (r : Route n z C) := total (fun e => e.keeps) r
def fieldBits (r : Route n z C) := total (fun e => e.fieldBits) r

theorem ledger (b : Setup α n z s) (h : C.Proper s) (r : Route n z C) :
    r.retained ≤ 2*(s.d-C.stage.level) ∧
    r.kept * (s.d/(2*s.z)) ≤ s.d-C.stage.level ∧
    r.fieldBits ≤ r.kept * (25*s.z) := by
  induction r with
  | done =>
    simp only [retained,kept,fieldBits,total,zero_mul]
    exact ⟨mul_nonneg (by norm_num) (sub_nonneg.mpr h.bounded),sub_nonneg.mpr h.bounded,le_rfl⟩
  | @more C D k e q ih =>
    obtain ⟨u,v,w⟩ := ih ((e.paid b h).step.proper h)
    obtain ⟨u',v',w'⟩ := e.account b h
    unfold retained kept fieldBits at *
    rw [total,total,total]
    exact ⟨by linarith,by linarith,by linarith⟩

end Route

end QIso.Agenda

