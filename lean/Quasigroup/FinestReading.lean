import Quasigroup.FinestTrim
import Quasigroup.CliffordReading

/-! Large-rank reduction including the multiplicities, simple module and exact commuting field of each representative block. All data are obtained from a faithful action and a single primitive classification premise. -/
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

theorem QuasiCut.read_every (A : QuasiCut G p d l) (room : needed c d ≤ l^2)
    (bound : 8*d ≤ l^2) (i : A.I) : Nonempty (A.model room i).Split :=
  (A.model room i).reading (A.irr i) (A.prim i) (A.rank_lower room i 8 bound)

theorem QuasiCut.below (A : QuasiCut G p d l) (room : needed c d ≤ l^2) :
    (A.large room).domain ≤ domain p l G := by
  rw [←A.intrinsic]
  exact (A.all.below (Cut.Section.keep (fun i => ↥(A.R i)) (A.tall room))).trans
    (A.cut.below (Cut.Section.family A.row))

theorem readable [Finite G] [FiniteDimensional (ZMod p) V]
    (law : PrimitiveLaw.{u,u,u} p c) (f : Function.Injective (SmallSlot.action G V))
    (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) (big : 9 ≤ l) :
    ∃ A : MatrixCut G p d l, A.cut.domain ≤ domain p l G ∧ ∀ i, Nonempty (A.T i).Split := by
  obtain ⟨A⟩ := exact_restriction law f cap budget
  refine ⟨A.toMatrix budget,A.below budget,fun j => ?_⟩
  exact (A.model budget j.val).reading (A.irr j.val) (A.prim j.val)
    (big.trans (A.height budget j))

theorem field_and_rank [Finite G] [FiniteDimensional (ZMod p) V]
    (law : PrimitiveLaw.{u,u,u} p c) (f : Function.Injective (SmallSlot.action G V))
    (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) (big : 9 ≤ l) :
    ∃ A : MatrixCut G p d l, (∀ i, Nonempty (A.T i).Split) ∧ A.cut.domain ≤ domain p l G ∧
      A.cut.domain.index ≤ p^((costLog d + (l+6))*d) ∧
      (∑ i, (A.T i).degree * (A.T i).rank ≤ d) ∧
      l * (∑ i, (A.T i).degree) ≤ d ∧ l * Fintype.card A.I ≤ d := by
  obtain ⟨A,u,r⟩ := readable law f cap budget big
  exact ⟨A,r,u,A.cost,A.total,A.degree_mass,A.few⟩

end QIso.Finest

