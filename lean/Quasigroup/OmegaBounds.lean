import Quasigroup.Omega

/-!
# Basic inequalities for Ω and linear quotients

Only quotients, normal subgroups and exact extensions enter the
argument. Monotonicity on arbitrary subgroups is not used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Diagonal Overlap Subgroup Finset
universe u v
variable {G H : Type u} [Group G] [Group H]

theorem alt_index [Nontrivial G] {l : ℕ} (h : Alternating G l) : leastIndex G ≤ l := by
  obtain ⟨_,⟨e⟩⟩ := h
  let ρ := (alternatingGroup (Fin l)).subtype.comp e.toMonoidHom
  simpa using leastIndex_action ρ ((alternatingGroup _).subtype_injective.comp e.injective)

theorem factor_bounds [Nontrivial G] [Finite G] (h : Nonabelian G) :
    Real.logb 2 (leastIndex G) ≤ factorWeight G ∧ factorWeight G ≤ bits G := by
  by_cases a : ∃ l, Alternating G l
  · obtain ⟨l,hl⟩ := a
    rw [factor_alt h hl]
    have he : (l:ℝ) = Real.logb 2 (2^l) := by
      rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one]
    rw [he,bits]
    have lo : leastIndex G ≤ 2^l := (alt_index hl).trans Nat.lt_two_pow_self.le
    have up : 2^l ≤ Nat.card G := by
      obtain ⟨l5,⟨e⟩⟩ := hl
      rw [Nat.card_congr e.toEquiv]
      have hf := factorial_cost l5
      rw [← alt_order l5] at hf
      omega
    exact ⟨Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (leastIndex_pos G))
      (by exact_mod_cast lo),Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast up)⟩
  · rw [factorWeight,if_pos h,degreeCost,dif_neg a,bits]
    have hle := leastIndex_le (bot_ne_top (α := Subgroup G))
    rw [index_bot] at hle
    exact ⟨le_rfl,Real.logb_le_logb_of_le (by norm_num)
      (Nat.cast_pos.mpr (leastIndex_pos G)) (Nat.cast_le.mpr hle)⟩

theorem factor_pos [Nontrivial G] [Finite G] (h : Nonabelian G) : 1 ≤ factorWeight G := by
  have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
    (show (2:ℝ) ≤ leastIndex G by exact_mod_cast leastIndex_two G)
  rw [Real.logb_self_eq_one (by norm_num)] at le
  exact le.trans (factor_bounds h).1

theorem simple_bounds [IsSimpleGroup G] [Finite G] :
    0 ≤ factorWeight G ∧ factorWeight G ≤ xi G := by
  by_cases h : Nonabelian G
  · rw [xi_simple h]
    exact ⟨zero_le_one.trans (factor_pos h),(factor_bounds h).2⟩
  · rw [factorWeight,if_neg h]
    exact ⟨le_rfl,xi_nonneg _⟩

theorem Series.limits {a : ℝ} [fG : Finite G] (m : Series omegaWeight G a) :
    0 ≤ a ∧ a ≤ xi G := by
  revert fG
  induction m with
  | nil => intro _; exact ⟨le_rfl,xi_nonneg _⟩
  | @step G T _ _ _ a q hq _ ih =>
    intro fG
    letI := Finite.of_surjective _ hq
    have h := simple_bounds (G := T)
    rw [xi_extension q hq]
    exact ⟨add_nonneg ih.1 h.1,add_le_add ih.2 h.2⟩

theorem omega_nonneg (G : Type u) [Group G] [Finite G] : 0 ≤ omegaSum G :=
  (omegaWeight.series G).limits.1

theorem omega_le_xi (G : Type u) [Group G] [Finite G] : omegaSum G ≤ xi G :=
  (omegaWeight.series G).limits.2

theorem Series.soluble {a : ℝ} [sG : IsSolvable G] (m : Series omegaWeight G a) :
    a = 0 := by
  revert sG
  induction m with
  | nil => intro _; rfl
  | @step G T _ _ _ a q hq _ ih =>
    intro sG
    have h := (IsSimpleGroup.comm_iff_isSolvable (G := T)).mpr (solvable_of_surjective hq)
    have c : ¬ Nonabelian T := by rintro ⟨x,y,he⟩; exact he (h x y)
    change a + factorWeight T = 0
    rw [ih,factorWeight,if_neg c,add_zero]

theorem omega_soluble (G : Type u) [Group G] [Finite G] [IsSolvable G] :
    omegaSum G = 0 := (omegaWeight.series G).soluble

theorem omega_quotient [Finite G] [Finite H] (f : G →* H) (hf : Function.Surjective f) :
    omegaSum H ≤ omegaSum G := by
  rw [omega_extension f hf]
  exact le_add_of_nonneg_left (omega_nonneg _)

theorem omega_normal [Finite G] (N : Subgroup G) [N.Normal] :
    omegaSum G = omegaSum N + omegaSum (G ⧸ N) := by
  have h := omega_extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at h

variable {I : Type v} {T : I → Type u} [∀ i, Group (T i)] [∀ i, Finite (T i)]

theorem omega_joint [Finite G] {S : Finset I} {f : ∀ i, G →* T i} (joint : Joint S f) :
    ∑ i ∈ S, omegaSum (T i) ≤ omegaSum G := by
  induction S using Finset.induction_on generalizing G with
  | empty => simpa using omega_nonneg G
  | @insert i S hi ih =>
    have onto := joint.onto (mem_insert_self i S)
    have j : Joint S (Overlap.restrict f (f i).ker) := by
      intro z
      obtain ⟨g,hg⟩ := joint (Function.update z i 1)
      have e : f i g = 1 := by simpa using hg i (mem_insert_self _ _)
      refine ⟨⟨g,e⟩,?_⟩
      intro k hk
      have ne : k ≠ i := by rintro rfl; exact hi hk
      exact (hg k (mem_insert_of_mem hk)).trans (Function.update_of_ne ne _ _)
    rw [sum_insert hi,omega_extension _ onto,add_comm (omegaSum (T i))]
    exact add_le_add_right (ih j) _

variable [∀ i, IsSimpleGroup (T i)]

theorem linear_input {c : ℝ}
    (bound : ∀ (E : Type u) [Group E] [Finite E] (p : ℕ), p.Prime →
      (∀ x y : E, x*y = y*x) → (∀ x : E, x^p = 1) →
      ∀ H : Subgroup (MulAut E), omegaSum H ≤ c*Real.logb 2 (Nat.card E))
    (nonab : ∀ i, Nonabelian (T i)) : LinearEstimate.{v,u,u} T c := by
  intro E g fe p hp comm pow H S f h
  apply le_trans _ (bound E p hp comm pow H)
  apply le_trans _ (omega_joint h)
  apply sum_le_sum
  intro i _
  rw [omega_simple]
  exact (factor_bounds (nonab i)).1

end QIso.Factors
