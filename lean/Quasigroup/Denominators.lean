import Quasigroup.PaidStep

/-! Actual log orders of the independent coordinate denominators.
The children of a split use the very same middle subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w
variable {α B G H : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {K : V.Names → Type u} [∀ i, Group (K i)]
    {A : V.Groups a K} [Group B] [Group G] [Group H] {e : V.Names → ℝ}

variable {M : V.Names → Type u} [∀ i, Group (M i)] [∀ i, Finite (M i)]
    {R S T : ∀ i, Subgroup (M i)}

def reserve (R : ∀ i, Subgroup (M i)) (i : V.Names) := bits (R i)

omit [Fintype α] in
theorem supply (sub : S ≤ R) (i : V.Names) : 0 ≤ reserve R i - reserve S i :=
  sub_nonneg.mpr (bits_mono (Subgroup.inclusion (sub i)) (Subgroup.inclusion_injective _))

omit [Fintype α] in
theorem exact_index (sub : S ≤ R) (i : V.Names) :
    Real.logb 2 (Nat.card (↥(R i) ⧸ (S i).subgroupOf (R i))) = reserve R i - reserve S i := by
  unfold reserve bits
  rw [eq_sub_iff_add_eq]
  conv_rhs => rw [((S i).subgroupOf (R i)).card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (sub i)).toEquiv,
    Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
      (Nat.cast_pos.mpr Nat.card_pos).ne']

omit [Fintype α] [∀ i, Finite (M i)] in
theorem split_index (R S T : ∀ i, Subgroup (M i)) (i : V.Names) :
    reserve R i - reserve T i =
      (reserve R i - reserve S i) + (reserve S i - reserve T i) := by ring

omit [Fintype α] in
theorem prune [Finite G] (sub : S ≤ R) (f : H →* G) (inj : Function.Injective f) :
    Step V G H (fun i => reserve R i - reserve S i) :=
  Step.restrict f inj (supply sub)

theorem consume [Finite H] [Finite G] [∀ i, Finite (K i)] [Subsingleton (K V.zero)]
    {π : H →* G} {D : Extension K π} {U : Subgroup H}
    (r : Maintains A) (enough : 3 ≤ a) (full : A.Full)
    (leaf : entire K) (m : D.TrueKernel U A) (σ : G →* B)
    (sub : S ≤ R) (slots : ∀ i, K i ≃ (↥(R i) ⧸ (S i).subgroupOf (R i))) :
    Step V σ.ker (after σ π U) (fun i => reserve R i - reserve S i) := by
  refine Step.terminal r enough full leaf m σ ?_
  intro i
  rw [bits,Nat.card_congr (slots i),exact_index sub]

end QIso.Glue.Family
