import Quasigroup.DigitTraceLog
import Quasigroup.LiftMeterJoin

/-! Append the right child's charges first, matching the reverse traversal. Restricting a board, copying it or enlarging a budget does not add a digit. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a : ℕ} {m : Prices}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open VectorChain
variable {A : Stage G} {H N : Subgroup G} {e i j : ℕ}
    {F : VectorChain.Frame A H e i} {R : VectorChain.Frame F.last N e j}


def PlanLog (L : Plan F a) (m : Prices) :=
  ∀ s, Log (L.reverse s).calls m

namespace PlanLog
variable {L : Plan F a} {K : Plan R b}

def join (u : PlanLog L m) (v : PlanLog K m) : PlanLog (L.join K) m :=
  fun s => (v s).append (u (K.reverse s).answer)

def recount (u : PlanLog L m) (le : a ≤ n) : PlanLog (L.recount le) m := u

def copy (u : PlanLog L m) (C : IndexBoard.Copy F.last H) : PlanLog (L.copy C) m :=
  fun s => u ⟨s.val,fun g => (C.agree g).symm.trans (s.property g)⟩

def change {F' : VectorChain.Frame A H e i} (eq : F = F') (L : Plan F' a) (u : PlanLog L m) :
    PlanLog ((congrArg (fun x => Plan x a) eq).mpr L) m := by
  subst F'
  exact u

def rename {t : ℕ} (eq : t = a) (u : PlanLog L m) :
    PlanLog ((congrArg (fun x => Plan F x) eq).mpr L) m := by
  subst t
  exact u

theorem empty (u : PlanLog L m) (s : F.last.board.Answer) (no : s.val = none) :
    (u s).fees = [] :=
  List.length_eq_zero_iff.mp ((u s).length.trans (L.reject s no).2)

end PlanLog

end QIso.DigitTrace

