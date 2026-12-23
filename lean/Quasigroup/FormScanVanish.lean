import Quasigroup.FormScanEncode
import Quasigroup.CliffordReading

/-! In special linear type, a determinant-one transvection forces the designated row to vanish on the hyperplane fixed by that transvection. -/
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

open Matrix
open scoped Matrix
variable {Z : T.E.U → T.E.U → T.K}
    (s : Regular T.E.act Z) (h : (T.E.aut T.overK).range = LinearEquiv.det.ker)

include s h

theorem vanish {I : Type} [Fintype I] [DecidableEq I]
    (b : T.E.U ≃ₗ[T.K] (I → T.K)) {i j : I} (n : i ≠ j) (y : T.E.U) (zero : b y j = 0) :
    Z (b.symm (Pi.single i 1)) y = 0 := by
  let R := transvection i j (1:T.K)
  let f := b.symm.toLinearMap.comp ((Matrix.toLin' R).comp b.toLinearMap)
  have det : LinearMap.det f = 1 := by
    have d : LinearMap.det f = LinearMap.det (Matrix.toLin' R) :=
      LinearMap.det_conj (Matrix.toLin' R) b.symm
    rw [d,← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact det_transvection_of_ne i j n 1
  let t := f.equivOfDetNeZero (det ▸ one_ne_zero)
  have m : t ∈ (T.E.aut T.overK).range := by
    rw [h,MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact det
  obtain ⟨g,e⟩ := m
  have eq (x : T.E.U) : b (T.E.act g x - x) = Pi.single i (b x j) := by
    have l : T.E.act g x = b.symm (R *ᵥ b x) := DFunLike.congr_fun e x
    rw [l,map_sub,b.apply_symm_apply]
    simp [R,transvection,add_mulVec,one_mulVec,single_mulVec]
    rfl
  have hy : T.E.act g y = y := sub_eq_zero.mp (b.injective (by
    rw [map_zero,eq,zero,Pi.single_zero]))
  let x := b.symm (Pi.single j 1)
  have hx : T.E.act g x = x + b.symm (Pi.single i 1) := by
    rw [add_comm,←sub_eq_iff_eq_add]
    apply b.injective
    rw [eq,b.apply_symm_apply]
    simp
  have a := s.fixed g x y
  rw [hy,hx,s.left] at a
  exact add_left_cancel (a.trans (add_zero _).symm)

end QIso.FormScan

