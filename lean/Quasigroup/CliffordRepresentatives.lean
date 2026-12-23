import Quasigroup.CliffordCompare
import Quasigroup.CutFaithful
import Quasigroup.CutBundleCriterion

/-! Under the same two structural hypotheses, every single chosen coordinate recovers its entire class. All choices are faithful, not only a minimum found by a search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

open Separation
namespace Family
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
  (F : Family.{u,u,u} W I p) (vol : ∑ i, (F.Q i).a ≤ d)
  (room : needed c d ≤ l^2) (law : PrimitiveLaw.{u,u,u} p c)

variable (cap : 35*d ≤ l^2) (graphs : ProjectiveLaw.{u,u,u} p)
set_option maxHeartbeats 860000
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192

variable {J : Finset I} (e : Cut.Choice (Cut.read (F.table vol room law)) J)

include cap graphs e

theorem least : Cut.LeastKernels (Cut.read (F.table vol room law)) J := by
  intro j i h
  exact (F.actual_kernels vol room law cap graphs (e.live j j.property) h.symm).le

theorem bijective (j : J) : Function.Bijective (F.evalMap vol room law j) :=
  ⟨Cut.eval_injective (Cut.read (F.table vol room law)) j.val
    (F.least vol room law cap graphs e j),F.eval_onto vol room law j⟩

theorem literal :
    Function.Bijective (Cut.sample (Cut.read (F.table vol room law)) J) := by
  have u := Cut.read_sur (F.table vol room law)
  have q := fun i => (F.table vol room law i).type
  exact ⟨Cut.injective_of_least _ q u (Cut.read_sep _ (F.separates vol room law)) e
    (F.least vol room law cap graphs e),Cut.Choice.full q u e⟩

end Family

end QIso.Clifford
