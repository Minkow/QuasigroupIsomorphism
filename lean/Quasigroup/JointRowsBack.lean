import Quasigroup.JointFixedRows

/-! Restore the linear rows with at most the original logarithmic
generator count. No index is spent on this restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

namespace FixedRows
variable {Q} (e : Q.FixedRows)

def target (v : Q.M) : e.active.M := (QuotientAddGroup.mk' e.D) v

def back (v : Q.M) (a : e.active.P.Solution (e.target v)) : Q.P.Solution v :=
  e.tail.finish Q.P v a

theorem back_size (v : Q.M) (a : e.active.P.Solution (e.target v)) :
    (e.back v a).val.number ≤ Nat.log2 (Nat.card Q.G) := by
  apply (e.tail.finish_bound Q.P v a).trans
  rw [Nat.sub_self,add_zero,Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right ((e.tail.U Q.P).card_le_card_group.trans
    (Q.P.through e.invariant).card_le_card_group)

theorem costs (f : Q.Fits m) :
    e.tail.steps ≤ m ∧ Nat.card Q.Y ≤ p^m := by
  refine ⟨e.tail.count.trans (e.E.finrank_le.trans f.1),?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos f.2
end FixedRows

end QIso.Tensor.Problem
