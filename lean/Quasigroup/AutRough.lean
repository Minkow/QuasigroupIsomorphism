import Quasigroup.ShortAnswer
import Quasigroup.SolublePrimitive

/-! Evaluation on a logarithmic generating set bounds the order of
any finite automorphism group, including a conjugation image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble
open Equiv MulAction Subgroup Factors Overlap
universe u v
variable {X : Type u} {J : Subgroup (Perm X)} {E : Type u} [Group E]

open Short

theorem aut_rough (E : Type u) [Group E] [Finite E] (H : Subgroup (MulAut E)) :
    Nat.card H ≤ Nat.card E ^ Nat.log 2 (Nat.card E) := by
  obtain ⟨L,_,t,w⟩ := Short.subset (Set.univ : Set E)
  rw [Subgroup.closure_univ] at t w
  rw [card_top] at w
  let ev : H → Fin L.length → E := fun f i => f.val (L.get i)
  have inj : Function.Injective ev := by
    intro f g e
    have le : groupOf L ≤ f.val.toMonoidHom.eqLocus g.val.toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      intro x m
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from m)
      exact congrFun e i
    rw [t] at le
    exact Subtype.ext (MulEquiv.ext fun x => le (mem_top x))
  refine (Nat.card_le_card_of_injective ev inj).trans ?_
  rw [Nat.card_fun,Nat.card_fin]
  exact Nat.pow_le_pow_right Nat.card_pos (Nat.le_log_of_pow_le (by decide) w)

theorem primitive_rough [Finite X] [Nonempty X] [IsSolvable J] [IsPreprimitive J X]
    [Nontrivial J] :
    Nat.card J ≤ Nat.card X ^ (Nat.log 2 (Nat.card X) + 1) := by
  obtain ⟨M,p,n,c,e⟩ := minimal_abelian J
  have t := normal_transitive c.nonzero
  have k := aut_rough M (conjugate M).range
  rw [normal_size e t] at k
  rw [←(conjugate M).ker.card_mul_index,index_ker,pow_succ']
  exact Nat.mul_le_mul (central_size t) k

theorem square_growth (r : ℕ) (pos : 1 ≤ r) : (r+1)^2 + 4 ≤ 4*2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · subst r; decide
    rw [pow_succ 2 r]
    have b : r < 2^r := Nat.lt_two_pow_self
    nlinarith [ih (by omega)]

end QIso.Soluble
