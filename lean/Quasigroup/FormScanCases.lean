import Quasigroup.FormScanFast
import Quasigroup.FormScanPolar
import Quasigroup.FormScanLinear
import Quasigroup.TrimChoose

/-! Decide the two classical branches and normalize the reference form. Failure of the invariant-row search means special linear type under the realization hypothesis. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,u,u} p} {N : Subgroup Q.Marginal}
    (T : Realization N)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
open Clifford.Embedded Trim
variable (S : List N) (gen : groupOf S = ⊤) (D : CyclicField.Data N Q.X)
    (M : CyclicField.Data.Model D T.E.U T.K T.E.act) (P : T.Split)

include gen M P
theorem no_table (e : fast S D = none) :
    (T.E.aut T.overK).range = LinearEquiv.det.ker := by
  rcases T.kind with a | ⟨O,h⟩
  · exact a
  obtain ⟨C,t⟩ := finds T O h S gen D M P
  rw [fast_eq,t] at e
  contradiction

theorem table {C : Bank D.V} (e : fast S D = some C) (r : 3 ≤ T.rank) :
    ∃ O : Polar.Model T.K T.E.U, Standard O.s ∧
      (T.E.aut T.overK).range = ⁅isometries O,isometries O⁆ ∧
      ∃ c : T.K, c ≠ 0 ∧ ∀ x y, read C x y = M.code (c * O.B (M.e x) (M.e y)) := by
  rw [fast_eq] at e
  rcases T.kind with a | ⟨O,h⟩
  · rw [misses T a r S gen D M] at e
    contradiction
  obtain ⟨U,v,m⟩ := normalize O
  rw [←v] at h
  exact ⟨U,m,h,identifies T U h S gen D M P e⟩

end QIso.FormScan

