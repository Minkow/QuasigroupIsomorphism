import Quasigroup.SiftRebuild
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Sum local filter costs using the sum of base lengths and the sum of table capacities. The estimate does not multiply two maxima by the number of indices. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {U : List X} {b k n q : ℕ}

variable {I : Type*} [Fintype I] {d s t : I → ℕ} {a c m : ℕ}

theorem allowance_len (h : n ≤ m) :
    allowance a c q n ≤ allowance a c q m :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem perSift_sum (h : ∑ i, d i ≤ a) (v : ∑ i, s i ≤ c) :
    ∑ i, perSift (d i) (s i) ≤ perSift a c := by
  apply le_trans _ (Nat.mul_le_mul_right _ h)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ ((Finset.single_le_sum (f := s)
      (fun x _ => Nat.zero_le _) (Finset.mem_univ i)).trans v)) _)

theorem perBuild_sum (h : ∑ i, d i ≤ a) (v : ∑ i, s i ≤ c) (q : ℕ) :
    ∑ i, perBuild (d i) (s i) q ≤ perBuild a c q := by
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ v))
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have ps := (Finset.single_le_sum (f := fun i => perSift (d i) (s i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (perSift_sum h v)
  have k := (Finset.single_le_sum (f := s)
    (fun x _ => Nat.zero_le _) (Finset.mem_univ i)).trans v
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ k) (Nat.succ_le_succ k)) _)) ps

theorem aggregate (h : ∑ i, d i ≤ a) (v : ∑ i, s i ≤ c) (r : ∀ i, t i ≤ m) (q : ℕ) :
    ∑ i, allowance (d i) (s i) q (t i) ≤ allowance a c q m := by
  apply le_trans (Finset.sum_le_sum fun i _ =>
    allowance_len (a := d i) (c := s i) (q := q) (r i))
  simp only [allowance,Finset.sum_add_distrib,← Finset.mul_sum]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (perSift_sum h v))
    (Nat.mul_le_mul_left _ (perBuild_sum h v q))

end QIso.Sims

