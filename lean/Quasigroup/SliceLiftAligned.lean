import Quasigroup.SliceLiftActive
import Quasigroup.SliceLiftScale
import Quasigroup.PrimeCutsDirect
import Quasigroup.PrimeCutsAllowance
import Quasigroup.ResidualScanLocal

/-! Transport the structural chart to the subgroup computed by the residual cut. The codomain is the actual image with its given alignment. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v
variable {G : Type u} [Group G] {I : Type u} [Fintype I] {D : I → Input G}
    {c d z L B m N : ℕ} {Z : QuotientScan.Result G}
    {E : ∀ i, (D i).Answer (rankCut d z)}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1860000
abbrev primeAt {l : ℕ} (D : I → Input G) (E : ∀ i, (D i).Answer l) (i : rows D E) :=
  (D i.1).p

variable (e : Z.data.view.range ≃* (∀ i : rows D E, component D E i.1 i.2))
abbrev aligned := e.toMonoidHom.comp Z.data.view.rangeRestrict

omit [Fintype I] in
theorem aligned_soluble (w : ResidualScan.Separated D Z d z L) :
    IsSolvable (aligned e).ker := by
  have a : (aligned e).ker = Z.data.view.rangeRestrict.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    exact (map_eq_one_iff e e.injective)
  rw [a,KernelScan.same_kernel]
  exact w.soluble

omit [Fintype I] in
theorem chart (P : Parameters c d z L B) (size : Nat.card Z.J ≤ 2^(B*d^2)) :
    Chart (aligned e) (primeAt D E) (B*d^2) (allowance B z) := by
  refine ⟨e.surjective.comp Z.data.view.rangeRestrict_surjective,fun i => ?_,fun i => ?_,size,?_⟩
  · exact (((E i.1).U i.2).A.uniform P.high ((E i.1).A.rank i.2) P.separation).perfect
  · exact (Fact.out : (D i.1).p.Prime)
  intro i Y _ _ f sur pf cent
  exact all_tests (p := (D i.1).p) P.high P.separation P.ratio
    ((E i.1).U i.2).A ((E i.1).A.rank i.2) f sur pf cent

end QIso.SliceLift

