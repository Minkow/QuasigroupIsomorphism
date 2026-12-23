import Quasigroup.NormalizeTwist

/-! The two consecutive linear systems in the given algebra.
No matrix coordinates or change of basis enter the definition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module SmallRoots
universe u v w t
variable {K : Type u} [Field K] [Finite K] {L : Type v} [Field L] [Finite L] [Algebra K L]

variable {A : Type t} [Ring A] [Algebra K A] (φ : L →ₐ[K] A)
    {ι : Type*} (b : Basis ι K L)

def equation (i : ι) : A →ₗ[K] A :=
  LinearMap.mulRight K (φ (b i)) - LinearMap.mulLeft K (φ ((b i)^Nat.card K))

def kernel := ⨅ i, LinearMap.ker (equation φ b i)

theorem passes (y : A) :
    y ∈ kernel φ b ↔ ∀ x : L, y * φ x = φ (x ^ Nat.card K) * y := by
  letI := Fintype.ofFinite K
  letI : FiniteDimensional K L := Module.Finite.of_finite
  let F := (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toLinearMap
  have applyF (x : L) : F x = x ^ Nat.card K := by
    rw [Nat.card_eq_fintype_card]
    exact congrFun (FiniteField.coe_frobeniusAlgEquivOfAlgebraic K L) x
  rw [kernel,Submodule.mem_iInf]
  simp only [LinearMap.mem_ker,equation,LinearMap.sub_apply,LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply,sub_eq_zero]
  refine ⟨?_,fun h i => h (b i)⟩
  intro h x
  let f := (LinearMap.mulLeft K y).comp φ.toLinearMap
  let g := (LinearMap.mulRight K y).comp (φ.toLinearMap.comp F)
  have e : f = g := by
    apply b.ext
    intro i
    change y*φ (b i) = φ (F (b i))*y
    rw [applyF,h]
  rw [← applyF]
  exact LinearMap.congr_fun e x

def solveTwist : A := by
  by_cases sol : ∃ y ∈ kernel φ b, y ≠ 0
  · let y := sol.choose
    by_cases scalar : ∃ u : K, y^finrank K L = algebraMap K A u
    · exact φ (takeNorm L scalar.choose⁻¹)*y-1
    exact 0
  exact 0

end QIso.CyclicMatrix
