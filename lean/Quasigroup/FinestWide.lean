import Quasigroup.FinestCentralLoss
import Quasigroup.FinestSplit

/-! The split matrix comparison requires a soluble kernel. Its excess over the prime core can be abelian. This interface retains the index and all coordinate bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
open Tensor Tensor.Problem Clifford
open Gluing Tensor.Problem.NaturalAction
variable {d l c : ℕ}
open Cut
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

structure WideCut (G : Type u) [Group G] (p d l : ℕ) [Fact p.Prime] where
  A : MatrixCut G p d l
  U : ∀ i, Trim.Choice (A.T i)
  below : A.cut.domain ≤ domain p l G
  floor : core p G ≤ A.cut.ambient
  ceiling : ⁅A.cut.ambient,A.cut.ambient⁆ ≤ core p G
  large : 19 ≤ l

namespace WideCut
variable (B : WideCut G p d l)

abbrev Y (i : B.A.I) := (B.U i).A.group
abbrev W := ∀ i, B.Y i
abbrev cut : Section G B.W := B.A.reduced B.U

theorem below_first : B.cut.domain ≤ domain p l G := (B.A.less B.U).trans B.below

theorem lower [Finite G] : core p G ≤ B.cut.ambient := by
  rw [Section.ambient,cut,B.A.unchanged]
  exact B.floor

theorem upper [Finite G] : ⁅B.cut.ambient,B.cut.ambient⁆ ≤ core p G := by
  rw [Section.ambient,cut,B.A.unchanged]
  exact B.ceiling

theorem index [Finite G] : B.cut.domain.index ≤ p^((costLog d + (l+6))*d) :=
  B.A.included B.U (le_trans (by decide : 13 ≤ 19) B.large)

theorem rank (i : B.A.I) : 4 ∣ (B.U i).A.rank ∧ l ≤ 2*(B.U i).A.rank+10 :=
  ⟨(B.U i).A.sizes.1,(B.A.rank i).trans (B.U i).A.sizes.2.2.2.2⟩

theorem points : ∑ i, (B.A.T i).degree * (B.U i).A.width ≤ d := B.A.points B.U

theorem isolated {a : ℕ} (r : 43 ≤ l) (cost : a^8 < 2^((l-14)/2)) :
    Isolation.Target B.W p a :=
  B.A.target B.U r cost

end WideCut

def SplitCut.wide (B : SplitCut G p d l) : WideCut G p d l where
  A := B.A
  U := B.U
  below := B.below
  floor := B.exact.ge
  ceiling := by
    rw [Section.ambient,B.exact]
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [commutatorElement_def]
    exact (core p G).mul_mem ((core p G).mul_mem ((core p G).mul_mem hx hy)
      ((core p G).inv_mem hx)) ((core p G).inv_mem hy)
  large := B.large

theorem wide_cut [Finite G] [FiniteDimensional (ZMod p) V] (law : PrimitiveLaw.{u,u,u} p c)
    (f : Function.Injective (SmallSlot.action G V))
    (cap : finrank (ZMod p) V ≤ d) (room : needed c d ≤ l^2) (wide : 19 ≤ l) :
    Nonempty (WideCut G p d l) := by
  obtain ⟨A⟩ := exact_restriction law f cap room
  let M := A.toMatrix room
  exact ⟨⟨M,fun i => (Trim.supply _ (wide.trans (M.rank i))).some,
    A.below room,(A.enclose room).1,(A.enclose room).2,wide⟩⟩

end QIso.Finest

