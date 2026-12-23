import Quasigroup.PrimitiveLinear

/-!
# Linear estimates with one unit of slack per nonzero block

Writing b = log₂ |E|, the budget is (max(a,6)+4)b − 4. The extra
four per block pay for the whole permutation quotient. A flag split
needs only the log-index price and has no permutation cost.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Finset
universe u
variable {p : ℕ} {E : Type u} [Group E] {H : Subgroup (MulAut E)}
    {w : Weight.{u}} {a : ℝ}

def linearConstant (a : ℝ) := max a 6 + 4

theorem Admissible.perm_le (h : Admissible w H) (G : Type u) [Group G] [Finite G] :
    w.total G ≤ permWeight.total G := by
  rcases h with rfl|⟨rfl,_⟩
  · exact index_compare.2.trans omegaWeight.le_plusCyclic
  rw [linearWeight,permWeight,Weight.account,Weight.account]
  exact add_le_add index_compare.2 le_rfl

theorem space_bit (E : Type u) [Group E] [Finite E] [Nontrivial E] : 1 ≤ bits E := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ Nat.card E by exact_mod_cast (Finite.one_lt_card (α := E)))
  rwa [Real.logb_self_eq_one (by norm_num)] at h

theorem block_budget [Finite E] (order : PrimitivePrice.{u}) (h : Admissible w H)
    (D : DirectBlocks H)
    (ih : ∀ i, w.total (D.action i).range ≤ linearConstant a * bits (D.V i)-4) :
    w.total H ≤ linearConstant a * bits E-4 := by
  have perm := (h.perm_le _).trans (perm_mass order D.perm.range)
  have total := (Weight.subdirect h.positive univ D.part D.detect).trans
    (sum_le_sum (fun i _ => (D.local_charge h.positive i).trans (ih i)))
  rw [sum_sub_distrib,← mul_sum,← D.size,sum_const,nsmul_eq_mul,card_univ] at total
  rw [w.image D.perm]
  exact (add_le_add total perm).trans (le_of_eq (by ring))

theorem linear_induction [Finite E] [Nontrivial E] (order : PrimitivePrice.{u})
    (jp : PrimitiveLinear.{u} a) (e : Elementary E p) (h : Admissible w H) :
    w.total H ≤ linearConstant a * bits E-4 := by
  induction n : Nat.card E using Nat.strong_induction_on generalizing E with
  | h m ih =>
    by_cases irr : Irreducible H
    · cases isEmpty_or_nonempty (DirectBlocks H) with
      | inl prim =>
        have hbasic := primitive_linear jp e h irr prim
        unfold linearConstant
        linarith [space_bit E]
      | inr blocks =>
        obtain ⟨D⟩ := blocks
        apply block_budget order h D
        intro i
        exact ih _ ((D.smaller i).trans_eq n) (e.image _ (D.onto i)) (h.local_action D i) rfl
    have eq : w = indexWeight := h.resolve_right (fun u => irr u.2.2)
    subst w
    letI : CommGroup E := { ‹Group E› with mul_comm := e.comm }
    unfold Irreducible at irr
    push_neg at irr
    obtain ⟨A,ha,hb,ht⟩ := irr
    haveI : Nontrivial A := (nontrivial_iff_ne_bot _).mpr hb
    haveI : Nontrivial (E ⧸ A) := by
      by_contra! sub
      exact ht (index_eq_one.mp (A.index_eq_card.trans Nat.card_unique))
    have sa : Nat.card A < m := by
      rw [← n]
      exact lt_of_le_of_ne A.card_le_card_group (fun e => ht (A.eq_top_of_card_eq e))
    have sq : Nat.card (E ⧸ A) < m := by
      rw [← n,A.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
    have b := ih _ sa (e.subgroup A) (H := ha.subAction.range) (.inl rfl) rfl
    have q := ih _ sq (e.image _ (QuotientGroup.mk'_surjective A))
      (H := ha.quotAction.range) (.inl rfl) rfl
    change indexMass H ≤ _
    refine ha.cost.trans ((add_le_add b q).trans ?_)
    rw [Stable.split A]
    linarith

theorem PrimitiveLinear.index_bound (jp : PrimitiveLinear.{u} a) (order : PrimitivePrice.{u}) :
    IndexMassBound.{u} (linearConstant a) := by
  intro E g fin p hp hc pow H
  rcases subsingleton_or_nontrivial E with t|t
  · haveI : Subsingleton H := ⟨fun x y => Subtype.ext
      (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩
    simp [index_soluble,Nat.card_unique]
  · have h := linear_induction order jp (p := p) (H := H) (w := indexWeight)
      ⟨hp,hc,pow⟩ (.inl rfl)
    exact h.trans (sub_le_self _ (by norm_num))

theorem soluble_linear [Finite E] (order : PrimitivePrice.{u}) (jp : PrimitiveLinear.{u} a)
    (e : Elementary E p) (irr : Irreducible H) [IsSolvable H] :
    bits H ≤ linearConstant a * bits E := by
  rcases subsingleton_or_nontrivial E with t|t
  · haveI : Subsingleton H := ⟨fun x y => Subtype.ext
      (MulEquiv.ext fun _ => Subsingleton.elim _ _)⟩
    simp [bits,Nat.card_unique]
  rw [← linear_soluble]
  exact (linear_induction order jp e (.inr ⟨rfl,inferInstance,irr⟩)).trans
    (sub_le_self _ (by norm_num))

end QIso.Factors
