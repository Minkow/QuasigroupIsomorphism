import Quasigroup.FlagScanBuild
import Quasigroup.FlagScanFaithful

/-! The sum of nontrivial layer sizes is at most the size of their product, including the empty and one-layer cases. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


theorem sum_powers {I : Type u} (p : ℕ) [Fact p.Prime] (a : I → ℕ)
    (pos : ∀ i, 0 < a i) (T : Finset I) :
    ∑ i ∈ T, p^a i ≤ p^(∑ i ∈ T, a i) := by
  classical
  have big {m : ℕ} (h : 0 < m) : 2 ≤ p^m :=
    (Fact.out : p.Prime).two_le.trans
      (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ m from h))
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,pow_add]
    rcases T.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · simp
    apply (Nat.add_le_add_left ih _).trans
    have h := big (pos i)
    have k := big (show 0 < ∑ j ∈ T, a j from (pos j).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj))
    nlinarith
end QIso.FlagScan

