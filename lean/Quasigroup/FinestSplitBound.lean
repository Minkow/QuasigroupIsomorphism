import Quasigroup.FinestSplit

/-! From an arbitrary faithful prime-field action to a product of split factors of rank divisible by four. No invariant flag, field of definition, or coordinate equivalences are supplied as input. -/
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

theorem split_cut (wide : 19 ≤ l) : Nonempty (SplitCut G p d l) := by
  obtain ⟨A,u,k,m,_⟩ := exact_classical law graphs f cap budget extra
  exact ⟨⟨A,fun i => (Trim.supply _ (wide.trans (A.rank i))).some,u,k,m,wide⟩⟩

theorem main_split {a : ℕ} (r : 43 ≤ l) (cost : a^8 < 2^((l-14)/2)) :
    ∃ B : SplitCut G p d l, B.cut.domain ≤ domain p l G ∧
      B.cut.map.ker.map B.cut.domain.subtype = core p G ∧
      B.cut.domain.index ≤ p^((costLog d + (l+6))*d) ∧
      (∑ i, (B.A.T i).degree * (B.U i).A.width ≤ d) ∧
      l * (∑ i, (B.A.T i).degree) ≤ d ∧
      (∀ i, 4 ∣ (B.U i).A.rank ∧ l ≤ 2*(B.U i).A.rank+10) ∧ Isolation.Target B.W p a := by
  obtain ⟨B⟩ := split_cut law graphs f cap budget extra (le_trans (by decide : 19 ≤ 43) r)
  exact ⟨B,B.below_first,B.unchanged,B.index,B.points,B.A.degree_mass,B.rank,B.isolated r cost⟩

end QIso.Finest

