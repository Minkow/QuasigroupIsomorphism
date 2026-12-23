import Quasigroup.AxisPlanRetain

/-! Multiply the per-axis charges before substituting the global volume bound. The exponent is linear in the total log volume, independent of the number of rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open AxisProduct SliceLift GridPanel CentralOrbit Separation Parabolic
universe u v w
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {pn : ι → ℕ} [∀ i, Fact (pn i).Prime]
    {a b m p N : ℕ} {k : ι → ℕ} {large : 256*(b+1)^3 < a}
    (d : Chart π pn a b)
    (A : ∀ i, Plan (roof π a i) (pn i) a b (k i) large)
set_option maxHeartbeats 1520000
set_option synthInstance.maxHeartbeats 208000
set_option synthInstance.maxSize 12000

variable [Fintype ι] (pos : ∀ i, 0 < k i) (vol : ∏ i, k i ≤ 2^N)

include pos vol

omit [∀ i, Fact (pn i).Prime] in
theorem component_bound [Fact p.Prime] (enough : 4*N ≤ m) (i : ι) :
    (k i)^4 ≤ p^m := by
  have a : k i ≤ ∏ i, k i := Finset.single_le_prod' (fun j _ => pos j) (Finset.mem_univ _)
  calc
    _ ≤ (2^N)^4 := Nat.pow_le_pow_left (a.trans vol) _
    _ ≤ p^m := by
      rw [←pow_mul,Nat.mul_comm N]
      exact (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos enough)

include d in
theorem cost [Finite G] (p : ℕ) :
    ((keep A p).map (restrictNatural π a pn p)).index ≤ 2^(28*N) := by
  letI : ∀ i, Finite (C i) := fun i => Finite.of_surjective _ (d.onto_roof i)
  rw [projected d,AxisProduct.price]
  have ksum : (∏ i : Match pn p, k i.val) ≤ ∏ i, k i := by
    have h : Function.Injective (Subtype.val : Match pn p → ι) := Subtype.val_injective
    rw [←Finset.prod_image h.injOn]
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
    exact fun i _ _ => pos i
  calc
    _ ≤ ∏ i : Match pn p, (k i.val)^28 := Finset.prod_le_prod' fun i _ => (A i.val).cost
    _ = (∏ i : Match pn p, k i.val)^28 := Finset.prod_pow _ _ _
    _ ≤ (2^N)^28 := Nat.pow_le_pow_left (ksum.trans vol) _
    _ = _ := by rw [←pow_mul,Nat.mul_comm]

end QIso.AxisPlan

