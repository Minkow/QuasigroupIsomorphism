import Quasigroup.TwistSystem

/-! The matrix model verifies the intrinsic construction but is
absent from all the data consumed by the algorithm. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]

variable {A : Type t} [Ring A] [Algebra K A] (φ : L →ₐ[K] A)
    {ι : Type*} (b : Basis ι K L)

variable {V : Type w} [AddCommGroup V] [Module K V] (E : A ≃ₐ[K] End K V)

abbrev action : L →ₐ[K] End K V := E.toAlgHom.comp φ

theorem translation (y : A) :
    y ∈ kernel φ b ↔ Twisted (action φ E) (E y) := by
  rw [passes,Twisted]
  apply forall_congr'
  intro x
  rw [← E.injective.eq_iff,map_mul,map_mul]
  rfl

theorem exists_twist (D : Model (action φ E)) : ∃ y ∈ kernel φ b, y ≠ 0 := by
  obtain ⟨z,hz,t⟩ := D.possible
  obtain ⟨y,rfl⟩ := E.surjective z
  exact ⟨y,(translation φ b E y).mpr t,fun h => hz (h ▸ map_zero E)⟩

omit [Finite K] in
theorem scalar (D : Model (action φ E)) {y : A} (ne : y ≠ 0)
    (t : Twisted (action φ E) (E y)) : ∃ u : K, y^finrank K L = algebraMap K A u := by
  obtain ⟨u,h,_⟩ := D.extract ((map_ne_zero_iff E E.injective).mpr ne) t
  exact ⟨u,E.injective (by rw [map_pow,E.commutes,h])⟩

include E in
theorem maximal [Nontrivial V] [FiniteDimensional K V]
    (large : 1 < finrank K L) (dim : finrank K L = finrank K V) :
    solveTwist φ b ≠ 0 ∧ ¬IsUnit (solveTwist φ b) := by
  let D := Classical.choice (model (action φ E) dim)
  have sol := exists_twist φ b E D
  let y := sol.choose
  have t := (translation φ b E y).mp sol.choose_spec.1
  have sc := scalar φ E D sol.choose_spec.2 t
  have q : E y ^ finrank K L = algebraMap K (End K V) sc.choose := by
    rw [← map_pow,← E.commutes]
    exact congrArg E sc.choose_spec
  have ans := D.normalize large ((map_ne_zero_iff E E.injective).mpr sol.choose_spec.2) t q
  have e : E (solveTwist φ b) = action φ E (takeNorm L sc.choose⁻¹)*E y-1 := by
    rw [solveTwist,dif_pos sol,dif_pos sc,map_sub,map_mul,map_one]
    rfl
  rw [← e] at ans
  exact ⟨(map_ne_zero_iff E E.injective).mp ans.1,fun u => ans.2 (u.map E)⟩

end QIso.CyclicMatrix
