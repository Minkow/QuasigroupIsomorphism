import Quasigroup.LeastAction

/-!
# Log order versus squared weight

The only large-order input is the trichotomy in Maróti, Theorem 1.1,
weakened by grouping the sporadic exceptions into degree at most 24
and bounding the product in the last case by n^(1+log₂ n).
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Overlap Diagonal Equiv Subgroup
universe u

def PrimitiveSize :=
  ∀ (G X : Type u) [Group G] [Finite G] [Finite X] [Nontrivial X] [MulAction G X],
    MulAction.IsPreprimitive G X → Function.Injective (MulAction.toPermHom G X) →
    Nat.card X ≤ 24 ∨ Nonempty (ProductAction G (Nat.card X)) ∨
      bits G ≤ (1 + Real.logb 2 (Nat.card X))*Real.logb 2 (Nat.card X)

variable {T : Type u} [Group T] [Finite T]

theorem factorial_log {l : ℕ} (h : Nat.card T ≤ l.factorial) :
    bits T ≤ (l:ℝ)*Real.logb 2 l := by
  have le : (Nat.card T : ℝ) ≤ (l:ℝ)^l := by exact_mod_cast h.trans (Nat.factorial_le_pow l)
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) le
  rwa [Real.logb_pow] at e

theorem alt_log {l : ℕ} (h : Alternating T l) : bits T ≤ (l:ℝ)^2 := by
  obtain ⟨l5,⟨e⟩⟩ := h
  have hT : Nat.card T ≤ l.factorial := by
    rw [Nat.card_congr e.toEquiv]
    have eq := alt_order l5
    omega
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr (show 0 < l by omega))
    (show (l:ℝ) ≤ 2^l by exact_mod_cast (Nat.lt_two_pow_self (n := l)).le)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  rw [sq]
  exact (factorial_log hT).trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

variable [IsSimpleGroup T]

theorem least_trichotomy (bound : PrimitiveSize.{u}) :
    leastIndex T ≤ 24 ∨ Nonempty (ProductAction T (leastIndex T)) ∨
      bits T ≤ (1 + Real.logb 2 (leastIndex T))*Real.logb 2 (leastIndex T) := by
  obtain ⟨A,ne,he⟩ := attained T
  have card : Nat.card (T ⧸ A) = leastIndex T := A.index_eq_card.symm.trans he
  haveI : Nontrivial (T ⧸ A) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [card]; exact leastIndex_two T)
  have prim : MulAction.IsPreprimitive T (T ⧸ A) := by
    apply (MulAction.isCoatom_stabilizer_iff_preprimitive T (QuotientGroup.mk (1 : T))).mp
    rw [MulAction.stabilizer_quotient]
    exact least_maximal A ne he
  let ρ := MulAction.toPermHom T (T ⧸ A)
  have h : ρ.ker ≤ A := by
    simpa only [Subgroup.normalCore_eq_ker] using A.normalCore_le
  have inj : Function.Injective ρ := (MonoidHom.ker_eq_bot_iff _).mp
    ((inferInstance : ρ.ker.Normal).eq_bot_or_eq_top.resolve_right
      (fun e => ne (top_unique (e.ge.trans h))))
  have b := bound T (T ⧸ A) prim inj
  rwa [card] at b

theorem square_cost (bound : PrimitiveSize.{u}) (na : Nonabelian T) :
    bits T ≤ 25 * (factorWeight T)^2 := by
  by_cases alt : ∃ l, Alternating T l
  · obtain ⟨l,h⟩ := alt
    rw [factor_alt na h]
    nlinarith [alt_log h,sq_nonneg (l:ℝ)]
  have eq : factorWeight T = Real.logb 2 (leastIndex T) := by
    rw [factorWeight,if_pos na,degreeCost,dif_neg alt]
  have lo : 1 ≤ Real.logb 2 (leastIndex T) := eq ▸ factor_pos na
  rw [eq]
  by_cases tiny : leastIndex T ≤ 24
  · have le : (leastIndex T : ℝ) ≤ 24 := by exact_mod_cast tiny
    have hb := factorial_log (simple_perm_bound T)
    nlinarith [mul_le_mul_of_nonneg_right le (zero_le_one.trans lo)]
  rcases least_trichotomy (T := T) bound with small|prod|small
  · exact (tiny small).elim
  · exact (alt ⟨_,(Classical.choice prod).alternating (by omega)⟩).elim
  · nlinarith

end QIso.Factors
