import Quasigroup.CliffordOccurrence

/-! Every pair of live blocks with the same scalar preimage has equivalent actions up to prime-field duality and exactly the same kernel. This uses the projective law of the tensor solver only. -/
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

abbrev source := residual (p^(l^2)) (⊤ : Subgroup F.act.ker)

def projection (i : I) : F.source (p := p) (l := l) →* retained (F.Q i) (p^(l^2)) :=
  Cut.read (F.table vol room law) i

theorem projection_full (i : I) : Function.Surjective (F.projection vol room law i) :=
  Cut.read_sur (F.table vol room law) i

variable {i j : I} (a : F.active vol room law i) (b : F.active vol room law j)
  (e : scalar (Cut.read (F.table vol room law)) i = scalar (Cut.read (F.table vol room law)) j)

include cap graphs e in
theorem match_copies (a : F.active vol room law i) (b : F.active vol room law j) :
    Alignment.Match (F.projection vol room law i) (F.projection vol room law j)
      (F.model vol room law i a).E.act (F.model vol room law j b).E.act p :=
  Alignment.fresh _ _ _ _ (F.projection_full vol room law i) (F.projection_full vol room law j)
    (F.active_live vol room law a).quasi (F.active_live vol room law b).quasi
    (F.reading vol room law cap a).some (F.reading vol room law cap b).some
    (F.above vol room law cap a) (F.above vol room law cap b) e (Cut.perfect_group _ _) graphs

include cap graphs e a in
theorem actual_kernels : (Cut.read (F.table vol room law) i).ker =
    (Cut.read (F.table vol room law) j).ker := by
  have t : F.active vol room law j := fun k => a (e.trans k)
  exact (F.match_copies vol room law cap graphs e a t).kernels
    (F.model vol room law i a).faithful (F.model vol room law j t).faithful

end Family

end QIso.Clifford

