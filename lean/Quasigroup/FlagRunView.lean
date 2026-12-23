import Quasigroup.FlagFrameRefine
import Quasigroup.StateImage
import Quasigroup.RecordProcedures
import Quasigroup.StackCoset

/-! A recursive state keeps only a source flag in each original space and one ambient translation. Number both colors on the original positions at every new state. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}

structure View (A : I → Axis.{u}) where
  flags : Atlas A
  offset : Changes A

namespace View
variable (s : View A) (c e : X → Z)

def board : Board s.flags.stabilizer :=
  Board.number c (fun x => e (s.offset • x)) _

def solution (g : Changes A) := s.offset⁻¹*g ∈ s.flags.stabilizer ∧ ScalarOrbit.Matches c e g

theorem position_count : (s.board c e).degree = Nat.card X := rfl

theorem board_iff (g : s.flags.stabilizer) :
    (s.board c e).Match g ↔ ScalarOrbit.Matches c e (s.offset*g.val) := by
  rw [board,Board.equal]
  exact forall_congr' fun x => by rw [mul_smul]; rfl

theorem leaves (g : Changes A) :
    s.solution c e g ↔ ∃ h : s.flags.stabilizer, (s.board c e).Match h ∧ s.offset*h.val = g := by
  constructor
  · intro u
    refine ⟨⟨_,u.1⟩,(s.board_iff c e _).mpr ?_,mul_inv_cancel_left _ _⟩
    exact (mul_inv_cancel_left s.offset g).symm ▸ u.2
  rintro ⟨h,p,rfl⟩
  exact ⟨by rw [inv_mul_cancel_left]; exact h.property,(s.board_iff c e _).mp p⟩

variable [Fintype I]

def send (r : State s.flags.stabilizer) :=
  Soluble.shrink (member A) (Records.shift s.offset (Sims.push s.flags.stabilizer.subtype r))

theorem send_ok (r : (s.board c e).Answer) : (reply (s.send r.val)).Correct (s.solution c e) := by
  intro g
  rw [s.leaves c e,send,Soluble.shrink_eq (member_iff A),Records.shift_eq,Sims.push_iff]
  exact exists_congr fun h => and_congr (r.property h) (eq_inv_mul_iff_mul_eq.symm)

end View

end QIso.FlagRun

