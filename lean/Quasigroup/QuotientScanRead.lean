import Quasigroup.QuotientScanJoint
import Quasigroup.QuotientScanBlock
import Quasigroup.RowScanCollect
import Quasigroup.RowScanRebuild

/-! Use the identical representative list in the acceptance test and the projection. A different choice among projectively equivalent rows could change the central kernel. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
variable {W I : Type u} [Group W] [Finite W] [Fintype I]
    (F : Family.{u,u,u} W I p)
    (vol : ∑ i, (F.Q i).a ≤ d) (room : needed c d ≤ l^2)
    (law : PrimitiveLaw.{u,u,u} p c)
    (π : G →* W) (A : ∀ i, Deck (F.Q i).X)
include vol room law
variable [Finite G] (sur : Function.Surjective π) (ok : IsSolvable π.ker)
    (ker : π.ker = core p G) (wide : 19 ≤ l) (cap : 8*d ≤ l^2)
    (L : List (Source F l)) (gen : groupOf L = ⊤)
    (B : Builder F l) (good : Sound F B)
include sur ok ker wide cap gen good

theorem read [DecidableEq I] (J : List I)
    (e : Cut.Choice (Cut.read (F.table vol room law)) J.toFinset) :
    ∃ M : WideCut G p d l, (∀ x : (Family.large W p l).comap π,
      accept F π vol room law (collect F A L B vol room law gen J) x = true ↔
        x.val ∈ M.cut.domain) ∧
      ∀ x : (Family.large W p l).comap π,
        (Data.pack (block F π A vol room law) J).view x = 1 ↔ x.val ∈ M.cut.ambient := by
  let R := rebuild F π vol room law sur ok ker e
  let T : ∀ i, Gate (R.R i) := fun i => gate F A L B vol room law gen i.val
  obtain ⟨M,k,h⟩ := joint R room wide T
    (fun i => low F vol room law A L gen B cap i.val (R.live i) (R.model room i))
    (fun i => tall F vol room law A L gen B cap i.val (R.live i) good wide (R.model room i))
  have align (x : R.cut.domain) (j : R.I) :
      R.read j (R.cut.map x j) = through F π vol room law j.val x :=
    reads F vol room law π sur ok e x j
  refine ⟨M,fun x => (collected F vol room law A L gen π B J x).trans
    (Iff.trans ?_ (h x)),fun x => ?_⟩
  · apply forall_congr'
    intro j
    exact iff_of_eq (congrArg (fun y => (T j).test y = true) (align x j).symm)
  rw [Data.packed,k]
  refine Iff.trans ?_ (all_iff R x).symm
  constructor
  · intro t j
    rw [align]
    exact t j.val (List.mem_toFinset.mp j.property)
  · intro t i hi
    let j : R.I := ⟨i,List.mem_toFinset.mpr hi⟩
    exact (align x j).symm.trans (t j)

end QIso.QuotientScan

