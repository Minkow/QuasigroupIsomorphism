import Quasigroup.PrimeBridgeBlocks
import Quasigroup.PrimeBridgePull

/-! The natural constituent theorem implies the numerical dichotomy for the original automorphism group, with the same constants c and 5. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.PrimeBridge
open Subgroup Tensor Tensor.Problem NaturalAction CyclicScan Gluing Clifford Moving
universe u v w
variable {E : Type u} [CommGroup E] [Finite E] {H : Subgroup (MulAut E)}
    {p : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 650000

attribute [local instance] rep
open Module Diagonal
variable [Nontrivial E] {c : ℕ}

def identify (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive E)]
    (H : Subgroup (MulAut E)) : H ≃* (plain p H (Additive E) (Additive E)).Marginal :=
  let f := SmallSlot.action H (Additive E)
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => injective H (congrArg Subtype.val h),f.rangeRestrict_surjective⟩

theorem dichotomy (law : PrimitiveLaw.{u,u,u} p c)
    (irr : Factors.Irreducible H) (empty : IsEmpty (DirectBlocks H))
    [Module (ZMod p) (Additive E)] :
    Nat.card H ≤ Nat.card E ^ c ∨
      ∃ (D : Subgroup H) (_ : D.Normal), D.index ≤ Nat.card E ^ 5 ∧
        IsSimpleGroup (centralQuotient D) ∧ Nonabelian (centralQuotient D) := by
  let Q := plain p H (Additive E) (Additive E)
  let e := identify p H
  have a : Nat.card E = p^Q.a := by
    change Nat.card (Additive E) = p ^ finrank (ZMod p) (Additive E)
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod]
  have size : Q.imageSize = Nat.card H := Nat.card_congr e.symm.toEquiv
  by_cases small : Nat.card H ≤ Nat.card E ^ c
  · exact .inl small
  have h : p^(c*Q.a) < Q.imageSize := by
    rw [size,Nat.mul_comm,pow_mul,←a]
    exact lt_of_not_ge small
  have pos : 0 < Q.a := finrank_pos_iff.mpr (inferInstanceAs (Nontrivial (Additive E)))
  obtain ⟨A,_⟩ := law Q pos (irreducible (p := p) irr) (primitive (p := p) empty) h
  obtain ⟨D,n,u,s,w⟩ := transfer e.symm A.R A.normal A.quasi
  refine .inr ⟨D,n,?_,s,w⟩
  rw [u,a,←pow_mul,Nat.mul_comm]
  exact A.small

end QIso.Factors.PrimeBridge

