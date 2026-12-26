import Supplement.Threshold.Bounds
import Supplement.Threshold.Choice
import Supplement.SmallIndexProof

/-!
# The primitive law from the residual automorphism bound

Take one actual simple submodule. Use its multiplicity and the
ambient conjugation action before calling the family comparison.
Return the same submodule, up to its explicit scalar descent.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
universe u w

theorem primitive_of_automorphisms (p : ℕ) [Fact p.Prime]
    (two : Factors.PairGeneration.{v}) (input : AutOrderInput.{v} p) :
    PrimitiveLaw.{u,v,w} p 40 := by
  intro Q pos irr prim big
  letI : Nontrivial Q.X := finrank_pos_iff.mp pos
  have card (k : ℕ) : Nat.card Q.X ^ k = p^(k*Q.a) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card,
      ←pow_mul,mul_comm]
  have price : Nat.card Q.X^40 < Nat.card Q.Marginal := by rw [card]; exact big
  have i := marginal_irr (N := ⊤) irr
  have j := marginal_prim (N := ⊤) prim
  obtain ⟨K,_,_,_,⟨A⟩⟩ := Matrix.frame i j
  obtain ⟨R,n,q,central,rough⟩ := A.force_section i j two price
  obtain ⟨D,U,_,_,_,_,_,_,_,ρ,ι,inj,hit,copies,faith,lin,d,size,amb⟩ :=
    Implementer.summand Q.Marginal.subtype R (marginal_irr irr) (marginal_prim prim)
      Q.Marginal.subtype_injective p
  obtain ⟨dim,strict⟩ := Threshold.bounds Q.Marginal.subtype_injective q central price
    ι inj hit copies lin d amb
  have order : Nat.card U^19 < Nat.card R := by
    by_contra! h
    have l := rough.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (h.trans (Nat.pow_le_pow_left size 19)) 2))
    rw [←pow_mul,←pow_add] at l
    exact price.not_ge l
  have a := Threshold.choice p two input q faith lin d dim order strict
  have index : R.index ≤ p^(5*Q.a) := by
    rw [←card]
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := R))
    rw [index_mul_card]
    exact Implementer.expense lin d (Implementer.classified_of p q faith lin d (by omega) a) size
      (amb.trans (Nat.mul_le_mul_left _ central))
  letI : Module (ZMod p) U := SmallIndex.prime p D U
  let E : Embedded R := ⟨U,ρ,ι,inj,hit⟩
  exact ⟨⟨R,n,q,index⟩,constituent_of E q faith lin d (by change 35 < finrank D U; omega) a⟩

end QIso.Supplement
