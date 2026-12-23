import Quasigroup.TensorChildren
import Quasigroup.ProperSearch
import Quasigroup.VectorSearch
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A tested subgroup is specified by its membership predicate
and an index bound.  In particular its generators and the generators
of the vector stabilizer are consequences, not extra inputs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable {Q : Problem.{u,v,w} p} {s : Q.Input}
open Schreier CyclicScan

structure Candidate (Q : Problem.{u,v,w} p) where
  H : Subgroup Q.G
  size : H.index ≤ p^(5*Q.a)
  test : Q.G → Bool
  ok : ∀ g, test g = true ↔ g ∈ H

def whole (Q : Problem.{u,v,w} p) : Q.Candidate where
  H := ⊤
  size := by rw [Subgroup.index_top]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  test := fun _ => true
  ok := fun _ => iff_of_true rfl (Subgroup.mem_top _)

namespace Candidate
variable (C : Q.Candidate) (s : Q.Input)

def list := intersection C.test s.val (p^(5*Q.a))

theorem limit : Small (groupOf s.val) C.H (p^(5*Q.a)) :=
  by_values (fun g => (g : Q.G ⧸ C.H)) C.size
    (fun _ _ _ _ h => QuotientGroup.eq.mp h.symm)

theorem generated : groupOf (C.list s) = C.H := by
  rw [list,intersection_result C.ok (C.limit s),s.property,top_inf_eq]

theorem length : (C.list s).length ≤ 2*s.val.length*p^(5*Q.a) :=
  intersection_size C.ok (C.limit s)

theorem order : Nat.card (Q.G ⧸ C.H) * Nat.card Q.X ≤ p^(6*Q.a) := by
  rw [← Subgroup.index_eq_card,Module.natCard_eq_pow_finrank (K := ZMod p),
    Nat.card_eq_fintype_card,ZMod.card]
  apply (Nat.mul_le_mul_right _ C.size).trans
  rw [← pow_add,show 5*Q.a+Q.a = 6*Q.a by omega]

theorem together (x : Q.X) :
    Small (groupOf s.val) (C.H ⊓ stabilizes x) (p^(6*Q.a)) := by
  refine by_values (fun g : Q.G => ((g : Q.G ⧸ C.H),g • x)) ?_ ?_
  · rw [Nat.card_prod]; exact C.order
  intro g _ h _ e
  have eq : g • x = h • x := congrArg Prod.snd e
  refine ⟨QuotientGroup.eq.mp (congrArg Prod.fst e).symm,?_⟩
  change (h⁻¹*g) • x = x
  rw [mul_smul,eq,inv_smul_smul]

def paid (x : Q.X) (U : Submodule (ZMod p) Q.X)
    (bal : Balanced p ↥(C.H ⊓ stabilizes x) U) (pos : 0 < Q.a) :
    Q.Division s := by
  let test := fun g => C.test g && fixes x g
  have ok : ∀ g, test g = true ↔ g ∈ C.H ⊓ stabilizes x := by
    intro g
    simp only [test,
      Bool.and_eq_true,C.ok,fixes_ok]; rfl
  refine ⟨_,_,Patch.buildRestriction _ test _ _ ok s.property (C.together s x),U,bal.1,
    ⟨?_,.inr ⟨le_rfl,bal.2.2⟩⟩,⟨?_,.inr ⟨le_rfl,bal.2.1⟩⟩⟩
  all_goals unfold Problem.a at pos ⊢
  · have := bal.2.2; omega
  have := bal.2.1; omega

end Candidate

def free (s : Q.Input) (U : Submodule (ZMod p) Q.X)
    (stable : InvariantUnder (⊤ : Subgroup Q.G) U.toAddSubgroup)
    (lo : U ≠ ⊥) (hi : U ≠ ⊤) : Q.Division s := by
  have n := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr lo)
  rw [finrank_bot] at n
  have e := U.finrank_quotient_add_finrank
  have b : Small (groupOf s.val) (⊤ : Subgroup Q.G) 1 := by
    refine by_values (fun _ => ()) ?_ (fun _ _ _ _ _ => Subgroup.mem_top _)
    simp
  exact ⟨⊤,1,Patch.buildRestriction _ _ _ _ Q.whole.ok s.property b,
    U,stable,⟨by unfold Problem.a; omega,.inl le_rfl⟩,⟨Submodule.finrank_lt hi,.inl le_rfl⟩⟩

end Problem
end QIso.Tensor
