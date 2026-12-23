import Quasigroup.Diagonal
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finite.Prod
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Two orders of projection and missing coordinates (§8)

The ambient product may have repeated isomorphic factors. Occurrences
are indexed separately. No assumption of normality on H is made.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Overlap
open Finset
universe u v
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
  (H : Subgroup (∀ i, T i))

def fixing (S : Finset I) : Subgroup (∀ i, T i) where
  carrier := {f | f ∈ H ∧ ∀ i ∈ S, f i = 1}
  one_mem' := ⟨H.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {f g} hf hg =>
    ⟨H.mul_mem hf.1 hg.1, fun i hi => by rw [Pi.mul_apply, hf.2 i hi, hg.2 i hi, one_mul]⟩
  inv_mem' := fun {f} hf => ⟨H.inv_mem hf.1, fun i hi => by rw [Pi.inv_apply, hf.2 i hi, inv_one]⟩

def projection (S : Finset I) (i : I) : Subgroup (T i) :=
  (fixing H S).map (Pi.evalMonoidHom T i)

@[simp] theorem fixing_empty : fixing H ∅ = H := by
  ext x
  simp [fixing]

@[simp] theorem fixing_all [Fintype I] : fixing H univ = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro x hx
  funext i
  exact hx.2 i (mem_univ _)

theorem one_step [DecidableEq I] (S : Finset I) (i : I) :
    Nat.card ↥(projection H S i) * Nat.card ↥(fixing H (insert i S)) =
      Nat.card ↥(fixing H S) := by
  let g := (Pi.evalMonoidHom T i).comp (fixing H S).subtype
  have r : g.range = projection H S i := by
    rw [show g = _ from rfl, MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  let e : ↥g.ker ≃ ↥(fixing H (insert i S)) := {
    toFun := fun x => ⟨x.val.val, x.val.property.1, by
      rw [Finset.forall_mem_insert]
      exact ⟨MonoidHom.mem_ker.mp x.property, x.val.property.2⟩⟩
    invFun := fun x =>
      ⟨⟨x.val, x.property.1, fun j hj => x.property.2 _ (mem_insert_of_mem hj)⟩,
        MonoidHom.mem_ker.mpr (x.property.2 _ (mem_insert_self _ _))⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  rw [← Nat.card_congr e, ← r, ← Subgroup.index_ker]
  exact Subgroup.index_mul_card _

variable [LinearOrder I]

theorem ordered (S : Finset I) :
    (∏ i ∈ S, Nat.card ↥(projection H (S.filter (· < i)) i)) *
      Nat.card ↥(fixing H S) = Nat.card H := by
  induction S using Finset.induction_on_max with
  | h0 => simp
  | step i S largest ih =>
    have hi : i ∉ S := fun hi => (lt_irrefl _ (largest _ hi))
    have a : (insert i S).filter (· < i) = S := by
      rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem largest]
    have b (j : I) (hj : j ∈ S) :
        (insert i S).filter (· < j) = S.filter (· < j) := by
      rw [filter_insert, if_neg (not_lt_of_ge (largest j hj).le)]
    rw [prod_insert hi, a]
    have prodEq :
        (∏ j ∈ S, Nat.card ↥(projection H ((insert i S).filter (· < j)) j)) =
        ∏ j ∈ S, Nat.card ↥(projection H (S.filter (· < j)) j) :=
      prod_congr rfl fun j hj => by rw [b j hj]
    rw [prodEq, mul_comm (Nat.card ↥(projection H S i)), mul_assoc,
      one_step, ih]

variable [Fintype I]

def left (i : I) := projection H (univ.filter (· < i)) i
def right (i : I) := projection H (univ.filter (i < ·)) i

theorem prod_cards : (∏ i, Nat.card ↥(left H i)) = Nat.card H := by
  simpa [left] using ordered H univ

variable [∀ i, Finite (T i)]

theorem left_cost : (∏ i, (left H i).index) = H.index := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card H from Nat.card_pos)
  rw [Subgroup.index_mul_card, ← prod_cards H, ← prod_mul_distrib,
    Nat.card_pi]
  exact prod_congr rfl fun i _ => Subgroup.index_mul_card _

theorem right_cost : (∏ i, (right H i).index) = H.index :=
  left_cost (I := Iᵒᵈ) (T := fun i => T (OrderDual.ofDual i)) H

omit [∀ i, Finite (T i)] in
/-- Commutators on the overlap have only one nontrivial coordinate. -/
theorem overlap (i : I) :
    ⁅left H i, right H i⁆ ≤ H.comap (MonoidHom.mulSingle T i) := by
  apply Subgroup.commutator_le.mpr
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  have hm : ⁅f,g⁆ ∈ H := by
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hf.1 hg.1) (H.inv_mem hf.1)) (H.inv_mem hg.1)
  change Pi.mulSingle i ⁅f i,g i⁆ ∈ H
  suffices Pi.mulSingle i ⁅f i,g i⁆ = ⁅f,g⁆ by rw [this]; exact hm
  funext j
  change Pi.mulSingle i ⁅f i,g i⁆ j = ⁅f j,g j⁆
  rcases lt_trichotomy j i with h | rfl | h
  · rw [Pi.mulSingle_eq_of_ne h.ne, hf.2 j (mem_filter.mpr ⟨mem_univ _, h⟩)]
    simp
  · exact Pi.mulSingle_eq_same _ _
  · rw [Pi.mulSingle_eq_of_ne (ne_of_gt h), hg.2 j (mem_filter.mpr ⟨mem_univ _, h⟩)]
    simp

def Contained (i : I) := ∀ x : T i, Pi.mulSingle i x ∈ H

omit [∀ i, Finite (T i)] in
theorem full_both (i : I) [IsSimpleGroup (T i)] (h : Diagonal.Nonabelian (T i))
    (a : left H i = ⊤) (b : right H i = ⊤) : Contained H i := by
  have e := overlap H i
  rw [a, b, Diagonal.perfect h] at e
  exact fun x => e (Subgroup.mem_top x)

end QIso.Overlap

noncomputable section
open Finset
open scoped Classical
namespace QIso.Overlap

private theorem index_exists (G : Type*) [Group G] [Nontrivial G] :
    ∃ n : ℕ, ∃ U : Subgroup G, U ≠ ⊤ ∧ U.index = n :=
  ⟨_, ⊥, bot_ne_top, rfl⟩

def leastIndex (G : Type*) [Group G] [Nontrivial G] :=
  Nat.find (index_exists G)

theorem leastIndex_le {G : Type*} [Group G] [Nontrivial G] {U : Subgroup G}
    (ne : U ≠ ⊤) : leastIndex G ≤ U.index :=
  Nat.find_min' (index_exists G) ⟨U, ne, rfl⟩

theorem leastIndex_pos (G : Type*) [Group G] [Nontrivial G] [Finite G] :
    0 < leastIndex G := by
  obtain ⟨U, _, h⟩ := Nat.find_spec (index_exists G)
  rw [leastIndex, ← h]
  exact Nat.pos_of_ne_zero U.index_ne_zero_of_finite

variable {I : Type*} [LinearOrder I] [Fintype I] {T : I → Type*}
  [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)] [∀ i, Finite (T i)]
  (H : Subgroup (∀ i, T i)) (nonab : ∀ i, Diagonal.Nonabelian (T i))

include nonab in
theorem missing_product :
    (∏ i ∈ univ.filter (fun i => ¬Contained H i), leastIndex (T i)) ≤ H.index^2 := by
  calc
    _ ≤ ∏ i, ((left H i).index * (right H i).index) := by
      rw [prod_filter]
      apply Finset.prod_le_prod'
      intro i _
      have hl : 0 < (left H i).index := Nat.pos_of_ne_zero (left H i).index_ne_zero_of_finite
      have hr : 0 < (right H i).index := Nat.pos_of_ne_zero (right H i).index_ne_zero_of_finite
      split
      · rename_i absent
        by_cases e : left H i = ⊤
        · have ne : right H i ≠ ⊤ := fun b => absent (full_both H i (nonab i) e b)
          exact (leastIndex_le ne).trans (Nat.le_mul_of_pos_left _ hl)
        · exact (leastIndex_le e).trans (Nat.le_mul_of_pos_right _ hr)
      · exact Nat.mul_pos hl hr
    _ = _ := by rw [prod_mul_distrib, left_cost H, right_cost H, sq]

include nonab in
/-- Equation (8.3), with logarithms in bits and multiplicity by index. -/
theorem missing :
    (∑ i ∈ univ.filter (fun i => ¬Contained H i), Real.logb 2 (leastIndex (T i))) ≤
      2 * Real.logb 2 H.index := by
  let S := univ.filter (fun i => ¬Contained H i)
  have pos : 0 < ∏ i ∈ S, leastIndex (T i) :=
    prod_pos fun i _ => leastIndex_pos _
  have le : (∏ i ∈ S, (leastIndex (T i) : ℝ)) ≤ (H.index : ℝ)^2 := by
    exact_mod_cast missing_product H nonab
  have pos' : (0 : ℝ) < ∏ i ∈ S, (leastIndex (T i) : ℝ) := by exact_mod_cast pos
  have cost := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) pos' le
  rw [Real.logb_prod _ _ (fun i _ => (Nat.cast_pos.mpr (leastIndex_pos _)).ne'),
    Real.logb_pow] at cost
  norm_num at cost
  exact cost

/-- Every leftover letter is paid for, including an alternating block
of degree nine. The premise is the standard lower bound for Alt(5). -/
theorem alternating_charge {l m : ℕ} (hl : 5 ≤ l) (hm : 5 ≤ m) :
    (l : ℝ) ≤ 4*((l/5 : ℕ) : ℝ) * Real.logb 2 m := by
  have he : l ≤ 9*(l/5) := by omega
  have h : (l : ℝ) ≤ 9*((l/5 : ℕ) : ℝ) := by exact_mod_cast he
  have k : (2 : ℝ)^9 ≤ (m : ℝ)^4 := by
    have h5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
    exact (by norm_num : (2:ℝ)^9 ≤ 5^4).trans (pow_le_pow_left₀ (by norm_num) h5 _)
  have price := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num) k
  rw [Real.logb_pow, Real.logb_pow, show Real.logb 2 2 = 1 by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']] at price
  norm_num at price
  linarith [mul_le_mul_of_nonneg_left price (Nat.cast_nonneg (α := ℝ) (l/5))]

end QIso.Overlap
