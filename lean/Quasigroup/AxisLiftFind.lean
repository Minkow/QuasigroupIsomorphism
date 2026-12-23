import Quasigroup.AxisLiftEngine

/-! A nonempty fiber supplies a representative directly from the output of the auxiliary comparison. The identity fallback is unreachable on legal point generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000
open KnownBoard
variable (l : List Axis.{u})
variable (q : Probe (Register l))
    (w : Window n c ε) (law : Laws.{u} c)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
set_option maxHeartbeats 5200000

def representative {U : Type u} [Group U] : State U → U
  | none => 1
  | some (g,_) => g

theorem accepts {U : Type u} [Group U] {s : State U} {P : U → Prop}
    (ok : (reply s).Correct P) (existsPoint : ∃ t, P t) : P (representative s) := by
  cases s with
  | none =>
    obtain ⟨t,h⟩ := existsPoint
    exact ((show False from (ok t).mp h)).elim
  | some p =>
    obtain ⟨g,S⟩ := p
    exact (ok g).mpr (mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩)

def pick := representative (solve l q w law room).receipt.answer

theorem found (e : ∃ t, q.test (evaluate l t)) : q.test (evaluate l (pick l q w law room)) := by
  apply (board_iff _ _ _).mp
  apply accepts (solve l q w law room).correct
  exact e.imp (fun g => (board_iff l q g).mpr)

variable {l} (E : Cover G (space l).T) (Q : G → Probe (Register l))
    (ok : ∀ g t, (g,t) ∈ E.joint ↔ (Q g).test (evaluate l t))

include ok in
theorem valid (g : G) : (g,pick l (Q g) w law room) ∈ E.joint := by
  apply (ok _ _).mpr
  apply found
  obtain ⟨t,m⟩ := E.full g
  exact ⟨t,(ok _ _).mp m⟩

end QIso.AxisLift

