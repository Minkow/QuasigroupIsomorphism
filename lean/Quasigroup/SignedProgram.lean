import Quasigroup.SignedLeaf
import Quasigroup.LargeImage

/-! The restricted congruence call, the outer transversal and the
merge of its cosets together solve the original cocycle equation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing Gluing Gluing.Patch Tensor
attribute [local instance] diagonal
universe u v w t l r m i j
variable {G : Type w} [Group G] {X : Type t} [AddCommGroup X]
    {p : ℕ} [Fact p.Prime] [Module (ZMod p) X] [DistribMulAction G X]
    {δ : Type i} {d b n c : ℕ}

open Short
variable {M : Type r} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]
  {h L : ℕ}

open Glue Schreier

structure Program (p : ℕ) [Fact p.Prime] (G M : Type*) [Group G]
    [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M] (n h L : ℕ) where
  H : Subgroup G
  price : H.index ≤ L
  test : G → Bool
  law : ∀ g, test g = true ↔ g ∈ H
  leaf : Leaf.{v} p H M n h L

namespace Program
variable [Finite G] (D : Program p G M n h L) (S : List G) (gen : groupOf S = ⊤)

def restrict : Restriction D.H S L :=
  buildRestriction D.H D.test S L D.law gen
    (Reply.relative (by rw [Subgroup.relIndex_top_right]; exact D.price) le_top)

variable [FiniteDimensional (ZMod p) M] (P : Patch G M)

def solve (v : M) : P.Solution v :=
  let R := D.restrict S gen
  R.merge P v (D.leaf.reduce R.generators R.generates (P.on D.H)).solve

theorem correct (v : M) :
    (∀ g, P.error g = v ↔ (D.solve S gen P v).val.denotes g) ∧
    (D.solve S gen P v).val.number ≤ Nat.log2 (Nat.card G) + 2*(L-1) ∧
    (D.restrict S gen).reps.length ≤ L ∧
    (D.restrict S gen).generators.length ≤ 2*S.length*L := by
  let R := D.restrict S gen
  refine ⟨(D.solve S gen P v).property,?_,R.number,R.size⟩
  rw [two_mul,←add_assoc]
  apply R.output
  intro t
  apply (D.leaf.correct R.generators R.generates (P.on D.H) t).2.trans
  apply Nat.add_le_add_right
  rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
  exact Nat.log_mono_right D.H.card_le_card_group

end Program

end QIso.Signed
