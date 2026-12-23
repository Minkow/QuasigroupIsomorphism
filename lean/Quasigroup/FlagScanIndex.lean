import Quasigroup.FlagScanEarly

/-! A direct index bound for the short-constituent case. It depends on the sum of the squared constituent dimensions, with neither a permutation charge nor any classification assumption. -/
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


namespace Equipped
variable (E : Equipped p G V)

open Subgroup

theorem layers : E.flag.changeGroup.ker = ⨅ i, (E.flag.A i).view.ker := by
  ext g
  rw [Subgroup.mem_iInf]
  constructor
  · intro m i
    exact MonoidHom.mem_ker.mpr (AddEquiv.ext (E.flag.fixed m i))
  · intro h
    apply MonoidHom.mem_ker.mpr
    apply Subtype.ext
    funext i
    exact MonoidHom.mem_ker.mp (h i)

theorem kernel_index [Finite G] :
    E.flag.changeGroup.ker.index ≤ p^(∑ i, (E.flag.A i).size^2) := by
  rw [layers,← Finset.prod_pow_eq_pow_sum]
  apply (index_iInf_le _).trans
  refine Finset.prod_le_prod' (fun i _ => ?_)
  simpa only [Deck.length _ p] using ((E.layer i).index p (E.flag.A i).view)

theorem core_index [Finite G] {l : ℕ} (f : Function.Injective (SmallSlot.action G V))
    (h : E.narrow l = true) : (core p G).index ≤ (p^finrank (ZMod p) V)^l := by
  rw [← E.flag.kernel_eq f,←pow_mul,←E.flag.dimension,Finset.sum_mul]
  apply E.kernel_index.trans
  apply Nat.pow_le_pow_right (Fact.out : p.Prime).pos
  refine Finset.sum_le_sum fun i _ => ?_
  have b := of_decide_eq_true (List.all_eq_true.mp h i (E.order.all i))
  rw [Deck.length _ p] at b
  rw [sq]
  exact Nat.mul_le_mul_left _ b

end Equipped
end QIso.FlagScan

