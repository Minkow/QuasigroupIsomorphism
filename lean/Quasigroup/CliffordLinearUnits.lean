import Quasigroup.CliffordRankOne

/-! Special linear transvections supply the required coefficient family. The determinant used here is the determinant over the supplied extension field. -/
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

variable {N : Subgroup Q.Marginal}

namespace Embedded
variable (E : Embedded N) {K : Type v} [Field K] [Module K E.U]
open Polar.Symmetry
local notation "Alg" => algebra Q.Marginal.subtype N

open Matrix
open scoped Matrix

variable {I : Type t} [Fintype I] [DecidableEq I] {E} (s : E.Over K)
  (h : (E.aut s).range = LinearEquiv.det.ker)

include h in
theorem special_operators (f : Module.End K E.U) (u : LinearMap.det f = 1) :
    E.operator (fun x => f x - x) := by
  let e := f.equivOfDetNeZero (u ▸ one_ne_zero)
  have m : e ∈ (E.aut s).range := by
    rw [h,MonoidHom.mem_ker]
    apply Units.ext
    rw [LinearEquiv.coe_det]
    exact u
  obtain ⟨g,t⟩ := m
  exact E.displacement (u := fun x => f x) ⟨g,fun x => DFunLike.congr_fun t x⟩

include h in
theorem linear_entry (b : E.U ≃ₗ[K] (I → K)) {i j : I} (n : i ≠ j) :
    E.RankOne K := by
  let z : I → K := Pi.single i 1
  refine ⟨b.symm z,(fun x => b x j),?_,?_,?_⟩
  · rw [ne_eq,map_eq_zero_iff _ b.symm.injective]
    exact fun e => one_ne_zero ((Pi.single_eq_same _ _).symm.trans (congrFun e i))
  · intro c
    exact ⟨b.symm (fun _ => c),by simp only [b.apply_symm_apply]⟩
  intro c
  let L := transvection i j c
  let f := b.symm.toLinearMap.comp ((Matrix.toLin' L).comp b.toLinearMap)
  have det : LinearMap.det f = 1 := by
    have d : LinearMap.det f = LinearMap.det (Matrix.toLin' L) :=
      LinearMap.det_conj (Matrix.toLin' L) b.symm
    rw [d,← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact det_transvection_of_ne _ _ n c
  have eq : (fun x => f x - x) = (fun x => (c * b x j) • b.symm z) := by
    funext x
    apply b.injective
    change b (b.symm (transvection i j c *ᵥ b x) - x) = _
    rw [map_sub,b.apply_symm_apply,map_smul,b.apply_symm_apply,transvection,
      add_mulVec,one_mulVec,single_mulVec,add_sub_cancel_left]
    ext k
    by_cases e : k = i
    · subst k
      simp [z]
    simp [z,e]
  rw [←eq]
  exact special_operators s h f det

include h in
theorem linear_rank (a : 2 ≤ finrank K E.U) : E.RankOne K := by
  haveI : Nontrivial (Fin (finrank K E.U)) := Fin.nontrivial_iff_two_le.mpr a
  obtain ⟨i,j,n⟩ := exists_pair_ne (Fin (finrank K E.U))
  exact linear_entry s h (finBasis K E.U).equivFun n

end Embedded

end QIso.Clifford

