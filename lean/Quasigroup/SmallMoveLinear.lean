import Quasigroup.SmallMoveThin

/-! On the linear natural module one elementary transvection suffices, independently of the size of the scalar center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p} {N : Subgroup Q.Marginal}
  {m l c d : ℕ}
variable {E : Embedded N} {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Matrix
open scoped Matrix

theorem special (s : E.Over K) (h : (E.aut s).range = LinearEquiv.det.ker)
    (a : 2 ≤ finrank K E.U) : ∃ g, Thin E K g := by
  let I := Fin (finrank K E.U)
  haveI : Nontrivial I := Fin.nontrivial_iff_two_le.mpr a
  obtain ⟨i,j,n⟩ := exists_pair_ne I
  let b := (finBasis K E.U).equivFun
  let T := transvection i j (1:K)
  let f := b.symm.toLinearMap.comp ((Matrix.toLin' T).comp b.toLinearMap)
  have det : LinearMap.det f = 1 := by
    have d : LinearMap.det f = LinearMap.det (Matrix.toLin' T) :=
      LinearMap.det_conj (Matrix.toLin' T) b.symm
    rw [d,← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact det_transvection_of_ne i j n 1
  let t := f.equivOfDetNeZero (det ▸ one_ne_zero)
  have m : t ∈ (E.aut s).range := by
    rw [h,MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact det
  obtain ⟨g,e⟩ := m
  have eq (x : E.U) : b (E.act g x - x) = Pi.single i (b x j) := by
    have l : E.act g x = b.symm (T *ᵥ b x) := DFunLike.congr_fun e x
    rw [l,map_sub,b.apply_symm_apply]
    simp [T,transvection,add_mulVec,one_mulVec,single_mulVec]
    rfl
  refine ⟨g,⟨b.symm (Pi.single j 1),?_⟩,fun x => (b x j,0),
    fun a => b.symm (Pi.single i a.1),fun x => ?_⟩
  · intro z
    have h := eq (b.symm (Pi.single j 1))
    rw [z,map_zero,b.apply_symm_apply] at h
    exact zero_ne_one (by simpa using congrFun h i : (0:K) = 1)
  · apply b.injective
    rw [eq,b.apply_symm_apply]

end QIso.SmallMove

