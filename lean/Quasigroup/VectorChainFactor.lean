import Quasigroup.VectorChainOne
import Quasigroup.KernelScanTerms

/-! The generators are read in descending order of the derived index. At each step the preceding board kills the denominator. The exponent comes from the original kernel. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)

omit [H.Normal] in
theorem below (H : Subgroup G) (i : ℕ) : derived H i ≤ H := by
  induction i with
  | zero => exact le_rfl
  | succ i h => exact (commutator_le_self _).trans h

omit [H.Normal] in
include power in
theorem factor (i : ℕ) :
    Abelian (derived H (i+1)) (derived H i) (common P d) where
  le := commutator_le_self _
  diff x y := by
    have h := commutator_mem_commutator x.property y.property
    rw [div_eq_mul_inv,mul_inv_rev,←mul_assoc]
    exact h
  power x := by
    rw [power _ (below H i x.property)]
    exact Subgroup.one_mem _

omit [H.Normal] in
include v in
theorem first (A : Stage G) : A.board.Fixed (derived H R.length) := by
  rw [(v.done_iff _).mpr le_rfl]
  exact A.board.first

end QIso.VectorChain

