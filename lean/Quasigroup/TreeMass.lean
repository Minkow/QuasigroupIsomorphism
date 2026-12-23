import Quasigroup.KernelSplit

/-! A single bound for arbitrary row groups, including unsolved
subproblems. The proof uses the homogeneous tree alone. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u v w t
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a n : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)] [∀ i, Finite (K i)]
    {A : V.Groups a K}

def pool (V : Family P) (K : V.Names → Type v) [∀ i, Group (K i)] :=
  2 * ∑ x, bits (K (V.label x))

theorem pool_nonneg : 0 ≤ pool V K :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => bits_nonneg _)

theorem pool_cut : pool V (fun i => ↥(A.unary i)) ≤ pool V K :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
    bits_mono (A.emb _) Subtype.val_injective) (by norm_num)

theorem pool_split : pool V (lower K) + pool V (upper K) = pool V K := by
  unfold pool
  rw [← mul_add,← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun x _ => ?_)
  rw [add_comm]
  unfold bits
  conv_rhs => rw [(layer K (V.label x)).card_eq_card_quotient_mul_card_subgroup,
    Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
      (Nat.cast_pos.mpr Nat.card_pos).ne']

theorem free_mass (comm : ∀ x y : A.kernel, x*y = y*x) :
    (Fintype.card α : ℝ)*xi A.kernel ≤ pool V K := by
  rw [xi_abelian comm,mul_zero]
  exact pool_nonneg

theorem Tree.mass (tree : Tree A n) (enough : 3 ≤ a)
    (fixed : Subsingleton (K V.zero)) :
    (Fintype.card α : ℝ)*xi A.kernel ≤ pool V K := by
  induction tree with
  | @trivial K _ _ A _ e =>
    haveI := (Nat.card_eq_one_iff_unique.mp e).1
    exact free_mass fun _ _ => Subsingleton.elim _ _
  | @leaf K _ _ A r _ full leaf =>
    by_cases hp : prime K = 0
    · exact (mul_le_mul_of_nonneg_left (xi_le_bits _) (by positivity)).trans
        (kernel_cost r enough (SimpleBuild.of_leaf leaf hp) full)
    exact free_mass fun x y => Subtype.ext (funext fun i => ((vector leaf hp).2 i).1 _ _)
  | @shrink K _ _ A n r _ bad child ih =>
    exact (mul_le_mul_of_nonneg_left A.cut_mass (by positivity)).trans
      ((ih inferInstance).trans pool_cut)
  | @branch K _ _ A m n r _ full proper coarse fine left right =>
    refine (mul_le_mul_of_nonneg_left A.split_mass (by positivity)).trans ?_
    rw [mul_add]
    exact (add_le_add (right inferInstance) (left (QuotientGroup.mk'_surjective (layer K V.zero)).subsingleton)).trans_eq pool_split

theorem Maintains.mass [Subsingleton (K V.zero)] (r : Maintains A) (enough : 3 ≤ a) :
    (Fintype.card α : ℝ)*xi A.kernel ≤ pool V K := by
  obtain ⟨_,tree⟩ := stratify A r
  exact tree.mass enough inferInstance

end QIso.Glue.Family
