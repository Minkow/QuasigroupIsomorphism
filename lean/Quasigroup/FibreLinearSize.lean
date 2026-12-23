import Quasigroup.FibreLinearSolve
import Quasigroup.DetectorSize

/-! The number of columns is bounded by the sum of coordinate orders and the row count by the sum of the orders of the local products. These are bounds for the stored matrix itself. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLinear
open Module Gluing FlagScan Elimination Finset
universe u v w
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 14000
variable {p : ℕ} [Fact p.Prime] {I : Type u} {J : Type v}
    {E : I → Type w} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {strip : J → Finset I}

variable [Fintype I] [Fintype J] [∀ i, Finite (E i)] (B : Rows (ZMod p) E strip)

omit [Fintype J] in
theorem columns : width (inputs E) ≤ ∑ i, Nat.card (E i) := width_bound _

theorem ncard : {x | x ∈ directions B}.ncard ≤ ∑ i, Nat.card (E i) := by
  rw [show {x | x ∈ directions B} = ↑(directions B).toFinset from by
      ext; simp,Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans ((count B).trans_le columns)

theorem limits : width (outputs B) ≤ ∑ j, Nat.card (Slice E (strip j)) := by
  letI : ∀ j, Finite (B.D j) := fun j => Finite.of_surjective _ (B.legal j).mkQ_surjective
  exact (width_bound _).trans (sum_le_sum fun j _ =>
    Nat.card_le_card_of_surjective _ (B.legal j).mkQ_surjective)

variable {n k a : ℕ} (pos : 0 < n) (cap : ∀ i, Nat.card (E i) ≤ n^k)
    (short : ∀ j, (strip j).card ≤ a)

omit [Fintype J] in
include cap in
theorem column_bound : width (inputs E) ≤ Nat.card I * n^k := by
  refine columns.trans ?_
  simpa only [Finset.sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    sum_le_sum (s := univ) (fun i _ => cap i)

include pos cap short in
theorem row_bound (d : Space B.D) : (matrix B d).length ≤ Nat.card J * n^(k*a) := by
  rw [rows]
  letI : ∀ j, Finite (B.D j) := fun j => Finite.of_surjective _ (B.legal j).mkQ_surjective
  refine (width_bound _).trans ?_
  simpa only [Finset.sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using
    (sum_le_sum (s := univ) (fun j _ => B.quotient_size j (short j) pos cap))

end QIso.FibreLinear

