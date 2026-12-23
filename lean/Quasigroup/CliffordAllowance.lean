import Quasigroup.CliffordExact

/-! Charge a prospective trimming index to each chosen block. The full bound includes the block permutation and the restriction, with the threshold paid only once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {W : Type v} [Group W] {I : Type t}

namespace Family
variable [Finite W] [Fintype I] (F : Family.{u,v,t} W I p)
  (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,v,v} p c)

variable {J : Finset I} (e : Cut.Choice (Cut.read (F.table vol room law)) J)
  {Y : J → Type v} [∀ i, Group (Y i)]
  (A : ∀ j : J, Cut.Section (retained (F.Q j.val) (p^(l^2))) (Y j))
  (f : G →* W) (onto : Function.Surjective f) (ok : IsSolvable f.ker)

omit [Finite W] in
include vol in
theorem volume_chosen : (∑ j : J, (F.Q j.val).a) ≤ d := by
  rw [←Finset.sum_subtype J (fun i => Iff.rfl) (fun i => (F.Q i).a)]
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans vol

include e in
theorem reserve (b : ℕ) : (large W p l).index * p^((l+b)*∑ j : J, (F.Q j.val).a) ≤
    p^((costLog d+(l+6+b))*d) := by
  let B := F.table vol room law
  have h := F.table_paid vol room law
  have z := (Fact.out : p.Prime).pos
  rw [large,Cut.kernel_cost (F.permutation vol room),mul_comm _ F.act.ker.index,
    mul_assoc,add_mul (costLog d),pow_add]
  apply Nat.mul_le_mul (F.fee vol)
  refine le_trans (Nat.mul_le_mul_right _ (Cut.cost B (F.separates vol room law))) ?_
  apply le_trans _ (Nat.pow_le_pow_right z (Nat.mul_le_mul_left (l+6+b) vol))
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.prod_pow_eq_pow_sum,←Finset.prod_pow_eq_pow_sum]
  refine Cut.combine _ _ _ (fun i => ((h i).bound z).trans
    (Nat.pow_le_pow_right z (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))) ?_
  intro j
  have k := (h j.val).kept (Cut.nonzero F.act.ker B e j)
  apply le_trans (Nat.mul_le_mul_right _ k)
  rw [←pow_add,←add_mul,show 6+(l+b) = l+6+b by omega]

end Family

end QIso.Clifford

