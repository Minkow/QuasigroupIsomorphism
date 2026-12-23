import Quasigroup.FinestReduced

/-! A split subquotient with kernel exactly the original prime core, and no extra exponent for taking split coordinates. -/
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

structure SplitCut (G : Type u) [Group G] (p d l : ℕ) [Fact p.Prime] where
  A : MatrixCut G p d l
  U : ∀ i, Trim.Choice (A.T i)
  below : A.cut.domain ≤ domain p l G
  exact : A.cut.map.ker.map A.cut.domain.subtype = core p G
  copies : ∀ i, Nonempty (A.T i).Split
  large : 19 ≤ l

namespace SplitCut
variable (B : SplitCut G p d l)

abbrev Y (i : B.A.I) := (B.U i).A.group
abbrev W := ∀ i, B.Y i
abbrev cut : Section G B.W := B.A.reduced B.U

theorem below_first : B.cut.domain ≤ domain p l G := (B.A.less B.U).trans B.below

theorem unchanged [Finite G] :
    B.cut.map.ker.map B.cut.domain.subtype = core p G :=
  (B.A.unchanged B.U).trans B.exact

theorem index [Finite G] : B.cut.domain.index ≤ p^((costLog d + (l+6))*d) :=
  B.A.included B.U (le_trans (by decide : 13 ≤ 19) B.large)

theorem rank (i : B.A.I) : 4 ∣ (B.U i).A.rank ∧ l ≤ 2*(B.U i).A.rank+10 :=
  ⟨(B.U i).A.sizes.1,(B.A.rank i).trans (B.U i).A.sizes.2.2.2.2⟩

theorem points : ∑ i, (B.A.T i).degree * (B.U i).A.width ≤ d := B.A.points B.U

theorem isolated {a : ℕ} (r : 43 ≤ l) (cost : a^8 < 2^((l-14)/2)) :
    Isolation.Target B.W p a :=
  B.A.target B.U r cost

end SplitCut

end QIso.Finest

