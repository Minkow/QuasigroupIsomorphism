import Quasigroup.TrimTarget
import Quasigroup.FinestExactClassical

/-! Simultaneous restriction to the split axes. On a retained row, the linear allowance already covers the entire cost. The coordinate maps are unchanged after inclusion. -/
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

namespace MatrixCut
variable (A : MatrixCut G p d l) (U : ∀ i, Trim.Choice (A.T i))

abbrev Y (i : A.I) := (U i).A.group

def reduced := A.trim (fun i => (U i).S)

theorem less : (A.reduced U).domain ≤ A.cut.domain := A.cut.below _

theorem agrees (x : (A.reduced U).domain) (i : A.I) :
    (U i).A.incl ((A.reduced U).map x i) =
      (A.T i).E.aut (A.T i).overK (A.cut.map ⟨x.val,A.less U x.property⟩ i) :=
  (U i).acts (Section.unbox (fun j => (U j).S) (A.cut.down (Section.family (fun j => (U j).S)) x) i)

theorem unchanged [Finite G] : (A.reduced U).map.ker.map (A.reduced U).domain.subtype =
    A.cut.map.ker.map A.cut.domain.subtype := by
  exact Section.preserve A.cut (Section.family (fun i => (U i).S))
    (Section.family_injective _ (fun i => (U i).mono))

theorem included [Finite G] (r : 13 ≤ l) :
    (A.reduced U).domain.index ≤ p^((costLog d + (l+6))*d) := by
  apply A.trim_price (b := 0) (fun i => (U i).S)
  intro i
  exact (U i).fee.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
    (Nat.mul_le_mul_right _ r))

theorem points : ∑ i, (A.T i).degree * (U i).A.width ≤ d := by
  apply le_trans _ A.total
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (U i).A.sizes.2.2.1

theorem target {a : ℕ} (r : 43 ≤ l) (cost : a^8 < 2^((l-14)/2)) :
    Isolation.Target (∀ i, (U i).A.group) p a :=
  Isolation.Target.product (fun i => (U i).A.uniform r (A.rank i) cost)

end MatrixCut

end QIso.Finest

