import Quasigroup.FormScanRatio
import Quasigroup.CliffordReading

/-! Specialize the comparison to a classical action. Every surviving pairing is a nonzero scalar multiple of the same reference form. -/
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

include h

theorem preserves (g : N) :
    ∀ x y, O.B (T.E.act g x) (T.E.act g y) = O.B x y := by
  have le : (T.E.aut T.overK).range ≤ isometries O := h.le.trans (commutator_le_self _)
  exact (le (show T.E.aut T.overK g ∈ (T.E.aut T.overK).range from ⟨g,rfl⟩)).1

theorem proportional (P : T.Split) {Z : T.E.U → T.E.U → T.K} (s : Regular T.E.act Z) :
    ∃ c : T.K, c ≠ 0 ∧ ∀ x y, Z x y = c * O.B x y := by
  have r : Regular T.E.act O.B.val := form O.B (preserves T O h)
  obtain ⟨k,m,_⟩ := P.field_exact (r.ratio s) (r.commutes s)
  have e (x y : T.E.U) : Z x y = O.B.σ k * O.B x y := by
    rw [←r.ratio_eq s,m]
    exact O.B.scale_left k x y
  refine ⟨_,?_,e⟩
  intro bad
  obtain ⟨x,nx⟩ := exists_ne (0 : T.E.U)
  exact nx (s.reg x (fun y => by rw [e,bad,zero_mul]))

end QIso.FormScan

