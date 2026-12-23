import Quasigroup.KernelCharge
import Quasigroup.SectionBound

/-!
# Following the intermediate kernels in chronological order (§7)

Only the new kernel over the preceding base has to inject into the
network of terminal solutions. We never assume that the whole
intermediate group is a group of table automorphisms.
-/
noncomputable section
set_option autoImplicit false
open Finset
namespace QIso.Factors
open Consistency Consistency.Network
universe u v w t
variable {α : Type u} {G H : Type v} [Group G] [Group H]
  {P : Table α} {e : α → ℝ}

/-- The argument e records the local logarithmic index spent at each
point. For free steps the budget may be carried over or decreased. -/
inductive Transition (P : Table α) (G H : Type v) [Group G] [Group H] (e : α → ℝ) : Prop
  | quotient (f : G →* H) (onto : Function.Surjective f) (nonneg : ∀ x, 0 ≤ e x)
  | quiet (f : H →* G) (comm : ∀ a b : f.ker, a*b = b*a) (nonneg : ∀ x, 0 ≤ e x)
  | layer {I : Type v} [Finite I] {C : I → Type v} [∀ i, Finite (C i)]
      {R : Pairs C} (N : Network R) (F : α → Finset I)
      (force : Forced P F R) (cover : ∀ i, ∃ x, i ∈ F x)
      (f : H →* G) (encode : f.ker ↪ Solution R)
      (pay : ∀ x, ∑ i ∈ F x, Real.logb 2 (Nat.card (C i)) ≤ e x)

theorem Transition.restrict (f : H →* G) (hf : Function.Injective f)
    (nonneg : ∀ x, 0 ≤ e x) : Transition P G H e := by
  refine .quiet f ?_ nonneg
  rw [(MonoidHom.ker_eq_bot_iff f).mpr hf]
  exact fun _ _ => Subsingleton.elim _ _

variable [Finite G] [Finite H] [Fintype α]

theorem Transition.charge (h : Transition P G H e) :
    (Fintype.card α : ℝ) * (xi H - xi G) ≤ 2 * ∑ x, e x := by
  classical
  have zero (le : xi H ≤ xi G) (nn : ∀ x, 0 ≤ e x) :
      (Fintype.card α : ℝ) * (xi H - xi G) ≤ 2 * ∑ x, e x :=
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr le)).trans
      (mul_nonneg (by norm_num) (sum_nonneg fun x _ => nn x))
  cases h with
  | quotient f onto nonneg => exact zero (xi_quotient f onto) nonneg
  | quiet f comm nonneg =>
    apply zero _ nonneg
    simpa [xi_abelian comm] using xi_le_extension f
  | @layer I _ C _ R N F force cover f encode pay =>
    letI := Fintype.ofFinite N.Part
    have hc : xi H - xi G ≤ Real.logb 2 (Nat.card (Solution R)) := by
      apply (sub_le_iff_le_add.mpr (xi_le_extension f)).trans
      apply (xi_le_bits _).trans
      exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr Nat.card_pos)
        (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ encode.injective))
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
      ((N.total_charge P F (encode 1) force cover).trans
        (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => pay x) (by norm_num)))

variable (K : ℕ → Type v) [∀ j, Group (K j)] [∀ j, Finite (K j)]
  (cost : ℕ → α → ℝ) {n : ℕ}

theorem history (steps : ∀ j < n, Transition P (K j) (K (j+1))
    (fun x => cost j x - cost (j+1) x)) :
    (Fintype.card α : ℝ) * (xi (K n) - xi (K 0)) ≤
      2 * ∑ x, (cost 0 x - cost n x) := by
  have h := sum_le_sum (s := range n) fun j hj => (steps j (mem_range.mp hj)).charge
  rw [← mul_sum, sum_range_sub (fun i => xi (K i)), ← mul_sum, sum_comm] at h
  simp_rw [sum_range_sub' (fun i => cost i _) n] at h
  exact h

theorem intermediate [Nonempty α] {b : ℝ}
    (start : ∀ a c : K 0, a*c = c*a) (cap : ∀ x, cost 0 x ≤ b)
    (last : ∀ x, 0 ≤ cost n x)
    (steps : ∀ j < n, Transition P (K j) (K (j+1))
      (fun x => cost j x - cost (j+1) x)) :
    xi (K n) ≤ 2*b := by
  have h := history K cost steps
  rw [xi_abelian start,sub_zero] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card α by positivity)
  apply h.trans
  have p := sum_le_sum (s := univ) fun x _ =>
    (sub_le_self (cost 0 x) (last x)).trans (cap x)
  rw [sum_const,card_univ,nsmul_eq_mul] at p
  linarith

/-- Z12b for every product section of the final kernel. This holds at
any intermediate time by applying it to the corresponding prefix. -/
theorem z12b [Nonempty α] {c d : ℝ}
    (start : ∀ a b : K 0, a*b = b*a) (cap : ∀ x, cost 0 x ≤ c*d)
    (last : ∀ x, 0 ≤ cost n x)
    (steps : ∀ j < n, Transition P (K j) (K (j+1))
      (fun x => cost j x - cost (j+1) x))
    {I : Type w} [Fintype I] {T : I → Type t} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Diagonal.Nonabelian (T i)) (A : Subgroup (K n))
    (f : A →* (∀ i, T i)) (hf : Function.Surjective f) :
    ∑ i, Real.logb 2 (Nat.card (T i)) ≤ 2*(c*d) :=
  (section_bound nonab A f hf).trans (intermediate K cost start cap last steps)

end QIso.Factors
