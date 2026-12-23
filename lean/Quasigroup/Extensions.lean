import Quasigroup.FullGroup

/-! Bounded extensions in the subgroup lattice. Adjoining a single
element costs at least one bit when strict and at most log₂ P when
P kills the group. No decomposition of G into primary parts is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy

variable {G : Type*} [AddCommGroup G] [Finite G] {U W A : AddSubgroup G}

theorem bits_mono (h : U ≤ W) : bits U ≤ bits W :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (order_strict.monotone h))

theorem bits_strict (h : U < W) : 1 + bits U ≤ bits W := by
  have h₁ : Nat.card U < Nat.card W := order_strict h
  obtain ⟨k,he⟩ := AddSubgroup.card_dvd_of_le h.le
  have hk : 2 ≤ k := by
    by_contra! ht
    have h' := Nat.mul_le_mul_left (Nat.card U) (show k ≤ 1 by omega)
    omega
  have hu : 0 < (Nat.card U:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have h₂ : (2:ℝ) * Nat.card U ≤ Nat.card W := by
    exact_mod_cast (show 2 * Nat.card U ≤ Nat.card W by
      rw [he,mul_comm]; exact Nat.mul_le_mul_left _ hk)
  have h₃ := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h₂
  rw [Real.logb_mul (by norm_num) hu.ne', Real.logb_self_eq_one (by norm_num)] at h₃
  exact h₃

theorem bits_cap (J : AddSubgroup G) : bits J ≤ Real.logb 2 (Nat.card G) :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))

theorem index_test (U W : AddSubgroup G) (k : ℕ) :
    bits W - bits U ≤ k ↔ Nat.card W ≤ 2^k * Nat.card U := by
  have hu : 0 < (Nat.card U:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hw : 0 < (Nat.card W:ℝ) := Nat.cast_pos.mpr Nat.card_pos
  rw [bits,bits,← Real.logb_div hw.ne' hu.ne',
    Real.logb_le_iff_le_rpow (by norm_num) (div_pos hw hu),Real.rpow_natCast,div_le_iff₀ hu]
  exact_mod_cast Iff.rfl

def adjoin (U : AddSubgroup G) (x : G) := U ⊔ AddSubgroup.closure {x}

omit [Finite G] in
theorem adjoin_self (U : AddSubgroup G) (x : G) : x ∈ adjoin U x :=
  AddSubgroup.mem_sup_right (AddSubgroup.subset_closure (Set.mem_singleton x))

omit [Finite G] in
theorem adjoin_le (hu : U ≤ A) {x : G} (hx : x ∈ A) : adjoin U x ≤ A :=
  sup_le hu ((AddSubgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hx))

omit [Finite G] in
theorem adjoin_lt {x : G} (hx : x ∉ U) : U < adjoin U x := by
  exact lt_of_le_not_ge le_sup_left (fun h => hx (h (adjoin_self _ _)))

omit [Finite G] in
theorem next_element (h : U < W) : ∃ x : G, U < adjoin U x ∧ adjoin U x ≤ W := by
  by_contra! he
  apply h.not_ge
  intro x hx
  by_contra hn
  exact he x (adjoin_lt hn) (adjoin_le h.le hx)

variable {P : ℕ} [NeZero P]

theorem adjoin_card (hP : ∀ x : G, P • x = 0) (U : AddSubgroup G) (x : G) :
    Nat.card (adjoin U x) ≤ P * Nat.card U := by
  let D : Unit → G := fun _ => x
  have h : (combine hP D).range = AddSubgroup.closure {x} := by
    rw [combine_range,generated]
    congr 1
    ext; simp [D,eq_comm]
  let F : (Unit → ZMod P) × U → adjoin U x := fun w =>
    ⟨w.2.val + combine hP D w.1,AddSubgroup.mem_sup.mpr ⟨_,w.2.property,_,
      h ▸ (show combine hP D w.1 ∈ (combine hP D).range from ⟨w.1,rfl⟩),rfl⟩⟩
  have hs : Function.Surjective F := by
    rintro ⟨a,ha⟩
    obtain ⟨u,hu,z,hz,e⟩ := AddSubgroup.mem_sup.mp ha
    rw [← h] at hz
    obtain ⟨c,rfl⟩ := hz
    exact ⟨(c,⟨u,hu⟩),Subtype.ext e⟩
  have e := Nat.card_le_card_of_surjective F hs
  rw [Nat.card_prod,Nat.card_pi] at e
  simpa [Nat.card_eq_fintype_card (α := ZMod P),ZMod.card] using e

theorem adjoin_bits (hP : ∀ x : G, P • x = 0) (L : ℕ) (hL : P ≤ 2^L)
    (U : AddSubgroup G) (x : G) : bits (adjoin U x) - bits U ≤ L :=
  (index_test _ _ _).mpr ((adjoin_card hP U x).trans (Nat.mul_le_mul_right _ hL))

/-- A trial can reach the optimum or can span the requested gap with
at most L bits of overshoot. -/
theorem intermediate (hP : ∀ x : G, P • x = 0) (L : ℕ) (hL : P ≤ 2^L)
    (t : ℕ) (hu : U ≤ A) :
    ∃ V : AddSubgroup G, U ≤ V ∧ V ≤ A ∧ bits V - bits U ≤ (t:ℝ)+L ∧
      (V = A ∨ (t:ℝ) ≤ bits V - bits U) := by
  letI : Finite (AddSubgroup G) :=
    Finite.of_injective (fun K : AddSubgroup G => (K : Set G)) SetLike.coe_injective
  let T := {V : AddSubgroup G | U ≤ V ∧ V ≤ A ∧ bits V - bits U ≤ (t:ℝ)+L}
  have he : U ∈ T := ⟨le_rfl,hu,by simp; positivity⟩
  obtain ⟨V,hv,hm⟩ := (Set.toFinite T).exists_maximalFor id T ⟨U,he⟩
  obtain ⟨h₁,h₂,h₃⟩ := hv
  refine ⟨V,h₁,h₂,h₃,or_iff_not_imp_left.mpr ?_⟩
  intro hne
  obtain ⟨x,hx,hA⟩ := next_element (lt_of_le_of_ne h₂ hne)
  by_contra! low
  have hmem : adjoin V x ∈ T :=
    ⟨h₁.trans hx.le,hA,by linarith [adjoin_bits hP L hL V x]⟩
  exact hx.not_ge (hm hmem hx.le)

end QIso.Entropy
