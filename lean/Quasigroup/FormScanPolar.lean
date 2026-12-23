import Quasigroup.FormScanExists
import Quasigroup.FormScanDecode
import Quasigroup.FormScanScalar
import Quasigroup.CyclicFieldReference

/-! Completeness and correctness on the isometry branch. Every accepted table, including the first one in an arbitrary input order, has the same zero locus and adjoint involution. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Subgroup
variable (O : Polar.Model T.K T.E.U)
    (h : (T.E.aut T.overK).range = ⁅isometries O,isometries O⁆)
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)

include gen M h P

theorem finds : ∃ C, search S D = some C :=
  exists_table S D M gen (cyclic D M (CyclicField.reference T P))
    (form O.B (preserves T O h))

theorem identifies {C : Bank D.V} (e : search S D = some C) :
    ∃ c : T.K, c ≠ 0 ∧ ∀ x y, read C x y =
      M.code (c * O.B (M.e x) (M.e y)) := by
  obtain ⟨Z,s,b⟩ := decode S D M gen (returns S D e)
  obtain ⟨c,n,t⟩ := proportional T O h P s
  refine ⟨c,n,fun x y => ?_⟩
  rw [b,encode,t]

end QIso.FormScan

