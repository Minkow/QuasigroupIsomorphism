import Quasigroup.Overlap

/-! Reuse the two projection orders from the composition-factor
argument. The subgroups below may be diagonally coupled. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PairedProjection
open Subgroup Finset
universe u t
variable {I : Type t} {G : I → Type u} [∀ i, Group (G i)]
    (P : Subgroup (∀ i, G i))

open Overlap

def single (i : I) := P.comap (MonoidHom.mulSingle G i)

structure Good (i : I) (Q : Subgroup (G i)) : Prop where
  le : single P i ≤ Q
  comm : ∀ a ∈ Q, ∀ b ∈ Q, ⁅a,b⁆ ∈ single P i

theorem included (i : I) (S : Finset I) (hi : i ∉ S) :
    single P i ≤ projection P S i := by
  intro a ha
  refine ⟨Pi.mulSingle i a,⟨ha,fun j hj => ?_⟩,Pi.mulSingle_eq_same i a⟩
  exact Pi.mulSingle_eq_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _

variable [Fintype I] [∀ i, Finite (G i)]

theorem joint :
    ∃ Q : ∀ i, Subgroup (G i), (∀ i, Good P i (Q i)) ∧
      ∏ i, (Q i).index ≤ P.index^2 := by
  letI : LinearOrder I := LinearOrder.lift' _ (Fintype.equivFin I).injective
  refine ⟨fun i => left P i ⊓ right P i,?_,?_⟩
  · intro i
    have e : P.comap (MonoidHom.mulSingle G i) = single P i := by
      unfold single
      congr 2
      exact Subsingleton.elim _ _
    refine ⟨le_inf (included P i _ (by simp)) (included P i _ (by simp)),?_⟩
    intro a ha b hb
    rw [← e]
    exact overlap P i (commutator_mem_commutator ha.1 hb.2)
  refine (prod_le_prod' fun i _ => index_inf_le (H := left P i) (K := right P i)).trans_eq ?_
  rw [prod_mul_distrib,left_cost,right_cost,sq]

end QIso.PairedProjection
