import Quasigroup.ManyFrames
import Mathlib.Tactic.Ring

/-! A direct lower bound on the fraction of usable conjugates.
Sample all pairs of maps. Invalid pairs can be sent to the identity
in every later application. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module LinearMap
universe u v w t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {F : Type w} [AddCommGroup F] [Module k F] {A B : Submodule k V}

variable {a : Pair k F V}

variable [FiniteDimensional k V] [FiniteDimensional k F]

def cost (F : Type w) [AddCommGroup F] [Module k F] (A B : Submodule k V) :=
  finrank k F * (finrank k A + finrank k (V ⧸ B) + 2*finrank k F)

theorem row_rank (a : Pair k F V) (B : Submodule k V) :
    finrank k B ≤ finrank k ↥(B ⊓ ker a.2 : Submodule k V) + finrank k F := by
  have s := Submodule.finrank_sup_add_finrank_inf_eq B (ker a.2)
  have t := (B ⊔ ker a.2 : Submodule k V).finrank_le
  have u := a.2.finrank_range_add_finrank_ker
  have r := (LinearMap.range a.2).finrank_le
  omega

theorem col_rank (a : Pair k F V) (A : Submodule k V) :
    finrank k V ≤ finrank k (V ⧸ Q A a) + finrank k A + finrank k F := by
  have e := (Q A a).finrank_quotient_add_finrank
  unfold Q at e ⊢
  have s := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.range a.1)
  have u := a.1.finrank_range_le
  omega

theorem rank_price (a : Pair k F V) (A B : Submodule k V) :
    finrank k (Pair k F V) ≤ cost F A B + finrank k (Rows B a × Cols A a) := by
  unfold Pair cost Rows Cols
  rw [finrank_prod,finrank_prod,finrank_linearMap k k,finrank_linearMap k k,
    finrank_linearMap k k,finrank_linearMap k k]
  have r := row_rank a B
  have c := col_rank a A
  have b := B.finrank_quotient_add_finrank
  have t : finrank k V+finrank k V ≤
      (finrank k A + finrank k (V ⧸ B) + 2*finrank k F) +
      (finrank k ↥(B ⊓ ker a.2 : Submodule k V) + finrank k (V ⧸ Q A a)) := by omega
  have d := Nat.mul_le_mul_left (finrank k F) t
  rw [mul_add,mul_add (finrank k F) _ (_+_),mul_add (finrank k F) _ (finrank k (V ⧸ Q A a))] at d
  simpa only [mul_comm (finrank k V) (finrank k F),mul_comm (finrank k (V ⧸ Q A a)) (finrank k F)]
    using d

variable [Finite k]

theorem finite_space (k : Type u) [Field k] [Finite k] (V : Type v) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] : Finite V :=
  Finite.of_equiv _ (IsNoetherian.finsetBasis k V).equivFun.symm.toEquiv

theorem density (room : finrank k F + finrank k A ≤ finrank k B) :
    Nat.card (Pair k F V) ≤ Nat.card k ^ cost F A B *
      {x : Pair k F V | Good A B x}.ncard := by
  obtain ⟨y,h⟩ := exists_good room
  letI : Finite (Pair k F V) := finite_space k _
  let f : (Rows B y × Cols A y) → {x : Pair k F V // Good A B x} :=
    fun z => ⟨encode y z,h.many z⟩
  have inj : Function.Injective f := fun _ _ e => encode_injective h.left (congrArg Subtype.val e)
  rw [← Nat.card_coe_set_eq]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective f inj))
  rw [Module.natCard_eq_pow_finrank (K := k) (V := Pair k F V),
    Module.natCard_eq_pow_finrank (K := k) (V := Rows B y × Cols A y),← pow_add]
  exact Nat.pow_le_pow_right Nat.card_pos (rank_price y A B)

end QIso.Glue.Frame
