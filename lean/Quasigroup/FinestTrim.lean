import Quasigroup.FinestClassical

/-! Transport any subsequent per-factor restrictions all the way back to the original matrix group. The accounting uses only the rank and field degree of a single copy in each class. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut

namespace MatrixCut
variable (A : MatrixCut G p d l)

abbrev R (i : A.I) := retained (A.Q i) (p^(l^2))

variable {Y : A.I → Type u} [∀ i, Group (Y i)]
  (B : ∀ i, Cut.Section (A.R i) (Y i))

def trim : Cut.Section G (∀ i, Y i) := A.cut.thenCut (Cut.Section.family B)

theorem trim_price {b : ℕ} (fee : ∀ i, (B i).domain.index ≤
    p^((l+b) * ((A.T i).degree * (A.T i).rank))) :
    (A.trim B).domain.index ≤ p^((costLog d + (l+6+b))*d) := by
  rw [trim,Cut.Section.multiply,Cut.Section.exact_price]
  apply le_trans _ (A.reserve b)
  apply Nat.mul_le_mul_left
  rw [Finset.mul_sum,←Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' (fun i _ => (fee i).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.mul_le_mul_left _ (A.T i).small)))

theorem strict (i : A.I) : l^2 < (A.T i).degree * (A.T i).rank ^ 2 := by
  rw [pow_two (A.T i).rank,←mul_assoc]
  exact (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    ((A.live i).order.trans_le (A.T i).order)

theorem field_bound (i : A.I) : (A.T i).degree * l ≤ d :=
  (Nat.mul_le_mul_left _ (A.rank i)).trans ((Finset.single_le_sum
    (f := fun j => (A.T j).degree * (A.T j).rank) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans A.total)

end MatrixCut

end QIso.Finest

