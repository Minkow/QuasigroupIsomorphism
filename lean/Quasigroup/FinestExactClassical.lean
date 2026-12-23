import Quasigroup.FinestFaithful
import Quasigroup.FinestPreserve

/-! Exact prime-power kernel at the original index budget, with the same two structural premises as in the tensor recursion. -/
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

set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable [Finite G] (S : Series p G V)
  (law : PrimitiveLaw.{u,u,u} p c) (graphs : ProjectiveLaw.{u,u,u} p)
  (f : Function.Injective (SmallSlot.action G V))
  (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) (extra : 35*d ≤ l^2)

variable [FiniteDimensional (ZMod p) V]
include law graphs f cap budget extra

theorem exact_classical : ∃ A : MatrixCut G p d l,
    A.cut.domain ≤ domain p l G ∧
    A.cut.map.ker.map A.cut.domain.subtype = core p G ∧
    (∀ i, Nonempty (A.T i).Split) ∧
    A.cut.domain.index ≤ p^((costLog d + (l+6))*d) ∧
    (∑ i, (A.T i).degree * (A.T i).rank ≤ d) ∧ l * (∑ i, (A.T i).degree) ≤ d := by
  obtain ⟨A,e⟩ := exact_rows law graphs f cap budget extra
  let B := A.toMatrix budget
  refine ⟨B,A.below budget,A.second e budget,?_,B.cost,B.total,B.degree_mass⟩
  have le : 8*d ≤ l^2 := (Nat.mul_le_mul_right d (by decide : 8 ≤ 35)).trans extra
  exact fun j => A.read_every budget le j.val

end QIso.Finest

