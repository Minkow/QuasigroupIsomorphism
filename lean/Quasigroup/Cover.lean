import Quasigroup.Closure
import Quasigroup.Counts

/-!
# Roots and support via the Latin property (§§2 and 7)

The greedy step counts *points* rather than batches. Histories retain
one original good point and the common set of added roots. Associativity
is never used.
-/
set_option autoImplicit false
noncomputable section
open Finset
namespace QIso.Table
universe u
variable {α : Type u} [DecidableEq α] [Fintype α] (P : Table α)

def grow (A : Finset α) (x : α) := A ∪ A.image (P.mul x)

/-- Pull the missing set back along a single left translation. -/
theorem missing (A : Finset α) (x : α) :
    (P.grow A x)ᶜ.card = ∑ y ∈ Aᶜ, if P.mul x y ∈ Aᶜ then 1 else 0 := by
  rw [sum_boole, Nat.cast_id]
  symm
  refine card_bij (fun y _ => P.mul x y) ?_ (fun _ _ _ _ h => (P.left x).injective h) ?_
  · intro y hy
    obtain ⟨outside, hit⟩ := mem_filter.mp hy
    apply mem_compl.mpr
    intro h
    rcases mem_union.mp h with bad | bad
    · exact mem_compl.mp hit bad
    · obtain ⟨z, hz, e⟩ := mem_image.mp bad
      exact mem_compl.mp outside ((P.left x).injective e ▸ hz)
  · intro z hz
    obtain ⟨y, rfl⟩ := (P.left x).surjective z
    have h := mem_compl.mp hz
    exact ⟨y, mem_filter.mpr ⟨mem_compl.mpr (fun hy =>
      h (mem_union_right _ (mem_image_of_mem _ hy))),
      mem_compl.mpr (fun hy => h (mem_union_left _ hy))⟩, rfl⟩

theorem missing_sum (A : Finset α) :
    (∑ x, (P.grow A x)ᶜ.card) = Aᶜ.card^2 := by
  have h (y : α) : (∑ x, if P.mul x y ∈ Aᶜ then 1 else 0) = Aᶜ.card := by
    calc
      _ = ∑ z, if z ∈ Aᶜ then 1 else 0 :=
        Fintype.sum_equiv (P.Rgt y) _ _ (fun _ => rfl)
      _ = _ := by rw [sum_boole, Nat.cast_id]; congr 1; ext z; simp
  simp_rw [P.missing A]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const, smul_eq_mul, sq]

theorem support_half (A : Finset α) (x : α)
    (forced : ∀ y ∉ A, P.mul x y ∈ A) : Fintype.card α ≤ 2*A.card := by
  have le : Aᶜ.card ≤ A.card := card_le_card_of_injOn (P.mul x)
    (fun y hy => forced y (mem_compl.mp hy)) (P.left x).injective.injOn
  rw [card_compl] at le
  omega

theorem majority (A : Finset α) (large : Fintype.card α < 2*A.card) (x : α) :
    ∃ y ∈ A, P.mul x y ∈ A := by
  by_contra! bad
  have le := P.support_half Aᶜ x fun y hy =>
    mem_compl.mpr (bad y (notMem_compl.mp hy))
  rw [card_compl] at le
  have := card_le_univ A
  omega

variable [Nonempty α]

theorem best_step (A : Finset α) :
    ∃ x, (P.grow A x)ᶜ.card * Fintype.card α ≤ Aᶜ.card^2 := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ (fun y => (P.grow A y)ᶜ.card) univ_nonempty
  refine ⟨x, ?_⟩
  have h := sum_le_sum hx
  rwa [P.missing_sum A, sum_const, card_univ, smul_eq_mul, mul_comm] at h

def uncovered (A : Finset α) : ℝ := (Aᶜ.card : ℝ) / Fintype.card α

theorem square (A : Finset α) :
    ∃ x, uncovered (P.grow A x) ≤ (uncovered A)^2 := by
  obtain ⟨x, hx⟩ := P.best_step A
  refine ⟨x, ?_⟩
  have n : (0:ℝ) < Fintype.card α := by positivity
  unfold uncovered
  field_simp
  exact_mod_cast hx

/-- The names of the roots suffice to reconstruct each point up to
the choice of a single starting letter from A. -/
theorem histories (A : Finset α) (h : ℕ) :
    ∃ R U : Finset α, R.card ≤ h ∧ uncovered U ≤ (uncovered A)^(2^h) ∧
      ∀ z ∈ U, ∃ a ∈ A, z ∈ P.gen (insert a (R : Set α)) := by
  induction h with
  | zero =>
    refine ⟨∅, A, by simp, by simp, fun z hz => ?_⟩
    exact ⟨z, hz, P.seed _ (Set.mem_insert _ _)⟩
  | succ h ih =>
    obtain ⟨R, U, size, bound, hist⟩ := ih
    obtain ⟨x, hx⟩ := P.square U
    refine ⟨insert x R, P.grow U x, (card_insert_le _ _).trans (Nat.succ_le_succ size), ?_, ?_⟩
    · rw [pow_succ (2:ℕ), pow_mul]
      exact hx.trans (pow_le_pow_left₀ (by unfold uncovered; positivity) bound _)
    · intro z hz
      have mono (a : α) : P.gen (insert a (R : Set α)) ⊆
          P.gen (insert a (↑(insert x R) : Set α)) :=
        P.gen_mono (Set.insert_subset_insert (coe_subset.mpr (subset_insert _ _)))
      rcases mem_union.mp hz with old | new
      · obtain ⟨a, ha, e⟩ := hist z old
        exact ⟨a, ha, mono a e⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp new
        obtain ⟨a, ha, e⟩ := hist y hy
        exact ⟨a, ha, P.gen_closed _ (P.seed _ (Set.mem_insert_of_mem _
          (mem_insert_self _ _))) (mono a e)⟩

theorem exponential_decay (A : Finset α) (h : ℕ) :
    (uncovered A)^(2^h) ≤
      Real.exp (-((2:ℝ)^h * ((A.card : ℝ) / Fintype.card α))) := by
  have n : (0:ℝ) < Fintype.card α := by positivity
  have e : uncovered A = -(A.card : ℝ) / Fintype.card α + 1 := by
    rw [uncovered, card_compl, Nat.cast_sub (card_le_univ A)]
    field_simp
    ring
  have h0 : 0 ≤ uncovered A := by unfold uncovered; positivity
  have step := Real.add_one_le_exp (-(A.card : ℝ) / Fintype.card α)
  rw [← e] at step
  apply (pow_le_pow_left₀ h0 step (2^h)).trans_eq
  rw [← Real.exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat, neg_div, mul_neg]

theorem more_than_half (A U : Finset α) (h : ℕ)
    (cover : (2:ℕ)^h*A.card ≥ Fintype.card α)
    (bound : uncovered U ≤ (uncovered A)^(2^h)) :
    Fintype.card α < 2*U.card := by
  have n : (0:ℝ) < Fintype.card α := by positivity
  have le : (1:ℝ) ≤ 2^h*((A.card : ℝ)/Fintype.card α) := by
    rw [← mul_div_assoc, le_div_iff₀ n, one_mul]
    exact_mod_cast cover
  have exp : Real.exp (-1) < 1/2 := by
    have t := Real.add_one_le_exp (1/2)
    have large : 2 < Real.exp 1 := by
      rw [show (1:ℝ) = 1/2+1/2 by norm_num, Real.exp_add]
      nlinarith
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) large
  have f : uncovered U < 1/2 :=
    (bound.trans (exponential_decay A h)).trans_lt
      ((Real.exp_le_exp.mpr (neg_le_neg le)).trans_lt exp)
  rw [uncovered, div_lt_iff₀ n, card_compl, Nat.cast_sub (card_le_univ U)] at f
  exact_mod_cast (show (Fintype.card α : ℝ) < 2*U.card by linarith)

/-- The same set R works for every output. Intermediate products need
not be added to the list being tested. -/
theorem two_good (A : Finset α) (h : ℕ) (cover : 2^h*A.card ≥ Fintype.card α) :
    ∃ R : Finset α, R.card ≤ h ∧ ∀ v, ∃ a ∈ A, ∃ b ∈ A,
      v ∈ P.gen (insert a (insert b (R : Set α))) := by
  obtain ⟨R, U, size, bound, hist⟩ := P.histories A h
  have more := more_than_half A U h cover bound
  refine ⟨R, size, fun v => ?_⟩
  obtain ⟨y, hy, hvy⟩ := P.majority U more v
  obtain ⟨a, ha, e⟩ := hist y hy
  obtain ⟨b, hb, f⟩ := hist _ hvy
  let S := insert a (insert b (R : Set α))
  have ymem : y ∈ P.gen S := P.gen_mono
    (Set.insert_subset_insert (Set.subset_insert _ _)) e
  have vymem : P.mul v y ∈ P.gen S := P.gen_mono (Set.subset_insert _ _) f
  have vm := (P.div_closed (P.gen_closed S) (Set.toFinite _) ymem vymem).2
  rw [P.recover_right] at vm
  exact ⟨a, ha, b, hb, vm⟩

end QIso.Table
