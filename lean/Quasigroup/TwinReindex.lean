import Quasigroup.TwinStep
import Quasigroup.TwinExact

/-! The full product is reached without an index loss. In the
aligned case the only additional loss is bounded by one center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


namespace Step
variable (F : Step G A m)

def reindex (e : B ≃* A) : Step G B m :=
  (F.chain (change e)).widen (by rw [mul_one])

theorem reindex_apply (e : B ≃* A) (b : B) : (F.reindex e).fn b = F.fn (e b) := rfl

theorem reindex_inv (e : A ≃* B) (b : B) :
    e (e.symm b) = b := e.apply_symm_apply b

end Step

namespace Pair
variable {T : Pair G A B}

def Full.step (h : T.Full) : Step G (A × B) 1 := Step.change (T.product h).symm

theorem Full.read (h : T.Full) (a : A) (b : B) :
    T.x (h.step.fn (a,b)) = a ∧ T.y (h.step.fn (a,b)) = b := by
  have e := (T.product h).apply_symm_apply (a,b)
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

variable {e : A ≃* B} (h : T.Aligned e) (q : Quasi A) [Finite B]

def Aligned.step (small : Nat.card (center B) ≤ n) : Step G A n :=
  (Step.inside h.exactPair (h.price.trans small)).reindex (h.equiv q).symm

theorem Aligned.read (small : Nat.card (center B) ≤ n) (a : A) :
    T.x ((h.step q small).fn a) = a ∧ T.y ((h.step q small).fn a) = e a := by
  have t := h.transport q ((h.equiv q).symm a)
  rw [MulEquiv.apply_symm_apply] at t
  exact t
end Pair

end QIso.Twins
