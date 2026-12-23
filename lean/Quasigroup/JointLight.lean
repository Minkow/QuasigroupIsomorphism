import Quasigroup.DirectBudget
import Quasigroup.TensorFrontier

/-! An ambient vector split has at most the slot size in cosets.
There is no preliminary subgroup scan at a paid recursive split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Schreier CyclicScan
variable {Q} {s : Q.Input} {k q : ℕ}


structure Light (Q : Problem.{u,v,w} p) (s : Q.Input) extends Q.Division s where
  price : t ≤ p^Q.a

def freeLight (s : Q.Input) (U : Submodule (ZMod p) Q.X)
    (stable : InvariantUnder (⊤ : Subgroup Q.G) U.toAddSubgroup)
    (lo : U ≠ ⊥) (hi : U ≠ ⊤) : Q.Light s :=
  ⟨free s U stable lo hi,Nat.one_le_pow _ _ (Fact.out : p.Prime).pos⟩

def paidLight (s : Q.Input) (x : Q.X) (U : Submodule (ZMod p) Q.X)
    (bal : Balanced p ↥((⊤ : Subgroup Q.G) ⊓ stabilizes x) U) (pos : 0 < Q.a) :
    Q.Light s := by
  rw [top_inf_eq] at bal
  have size : Small (groupOf s.val) (stabilizes x) (p^Q.a) := by
    refine by_values (fun g => g • x) ?_ ?_
    · rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
    intro a _ b _ h
    change (b⁻¹*a) • x = x
    rw [mul_smul,show a • x = b • x from h,inv_smul_smul]
  have le : p^Q.a ≤ p^(6*Q.a) :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)
  refine ⟨⟨_,_,Patch.buildRestriction _ (fixes x) _ _ (fixes_ok x) s.property size,U,bal.1,
    ⟨?_,.inr ⟨le,bal.2.2⟩⟩,⟨?_,.inr ⟨le,bal.2.1⟩⟩⟩,le_rfl⟩
  all_goals unfold Problem.a at pos ⊢
  · have := bal.2.2; omega
  have := bal.2.1; omega

namespace Light
variable (d : Q.Light s)

abbrev up := d.toDivision.upper
abbrev down := d.toDivision.lower

theorem cost : 1 + d.t * (Direct.budget p d.up.a d.up.b + Direct.budget p d.down.a d.down.b)
    ≤ Direct.budget p Q.a Q.b :=
  Direct.combine (Fact.out : p.Prime).two_le d.top d.bot d.price
    d.U.finrank_quotient_add_finrank
end Light

end QIso.Tensor.Problem
