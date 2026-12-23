import Quasigroup.PrimeCutsInput

/-! Use the product of the original vector-space sizes. No rounding of a logarithm is needed at the individual primes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)

def volume := ∏ i, (D i).p ^ (D i).d
def exponent (a l : ℕ) := costLog a + (l+6)
def cutoff (c a : ℕ) := max (costLog a) (max 35 c) * a

theorem log_monotone {x y : ℕ} (h : x ≤ y) : costLog x ≤ costLog y := by
  simp only [costLog,Nat.log2_eq_log_two]
  exact Nat.add_le_add_right (Nat.log_mono_right h) _

theorem one (i : I) : (D i).p ^ (D i).d ≤ volume D := by
  refine Finset.single_le_prod' (f := fun j => (D j).p ^ (D j).d) ?_ (Finset.mem_univ i)
  intro j _
  exact Nat.one_le_pow _ _ (Fact.out : (D j).p.Prime).pos

theorem total : 2^(∑ i, (D i).d) ≤ volume D := by
  rw [←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => Nat.pow_le_pow_left (Fact.out : (D i).p.Prime).two_le _)

variable {D} (m : volume D ≤ 2^a)

include m in
theorem dimensions : ∑ i, (D i).d ≤ a :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((total D).trans m)

include m in
theorem dimension (i : I) : (D i).d ≤ a :=
  (Finset.single_le_sum (f := fun j => (D j).d) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (dimensions m)

include m in
theorem budgets (k : cutoff c a ≤ l^2) (i : I) :
    needed c (D i).d ≤ l^2 ∧ 35*(D i).d ≤ l^2 := by
  have u := dimension m i
  refine ⟨(Nat.mul_le_mul ?_ u).trans k,(Nat.mul_le_mul ?_ u).trans k⟩
  · exact max_le_max (log_monotone u) (max_le_max (by decide) le_rfl)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)

include m in
theorem supply [Finite G] (law : PrimitiveInput.{u} c)
    (r : 19 ≤ l) (k : cutoff c a ≤ l^2) :
    Nonempty (∀ i, (D i).Answer l) :=
  ⟨fun i => ((D i).get law r (budgets m k i).1).some⟩

include m in
theorem supply_exact [Finite G] (law : ClassicalFacts.{u,u,u} c)
    (r : 19 ≤ l) (k : cutoff c a ≤ l^2) :
    ∃ B : ∀ i, (D i).Answer l, ∀ i, (B i).cut.ambient = core (D i).p (D i).X := by
  choose B h using fun i => (D i).get_exact law r (budgets m k i).1 (budgets m k i).2
  exact ⟨B,h⟩

end QIso.PrimeCuts

