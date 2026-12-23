import Quasigroup.LayerRun
import Quasigroup.FibreActionNumber

/-! A finite permutation display may have a kernel. A faithful display is needed on the base, while the second display only needs to distinguish the independent coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000

structure Board (H : Type u) [Group H] where
  X : Type u
  [small : Finite X]
  labels : FlagScan.Deck X
  index : Number X := Number.first labels
  act : H →* Perm X

attribute [instance] Board.small

namespace Board
variable (A : Board G) (B : Board H)

def action : MulAction G A.X :=
  letI := Perm.applyMulAction A.X
  MulAction.compHom A.X A.act

def degree := Nat.card A.X

def Based := ∀ g, A.act g = 1 → g = 1

def pull (π : H →* G) : Board H where
  X := A.X
  labels := A.labels
  index := A.index
  act := A.act.comp π

def join (π : H →* G) : Board H where
  X := A.X ⊕ B.X
  labels := A.labels.sum B.labels
  act := {
    toFun h := Equiv.sumCongr (A.act (π h)) (B.act h)
    map_one' := by ext x; cases x <;> simp
    map_mul' a b := by ext x; cases x <;> simp
  }

theorem degree_join (π : H →* G) :
    (A.join B π).degree = A.degree + B.degree := Nat.card_sum

theorem fixes (π : H →* G) (h : H) :
    (A.join B π).act h = 1 ↔ A.act (π h) = 1 ∧ B.act h = 1 := by
  constructor
  · intro e
    exact ⟨Equiv.ext fun x => Sum.inl.inj (Equiv.congr_fun e (.inl x)),
      Equiv.ext fun y => Sum.inr.inj (Equiv.congr_fun e (.inr y))⟩
  rintro ⟨p,q⟩
  change Equiv.sumCongr (A.act (π h)) (B.act h) = 1
  rw [p,q]
  ext x
  cases x <;> rfl
end Board

end QIso.FibreAction

