import Quasigroup.NaturalRoot
import Quasigroup.JointBase

/-! Each elementary position has an additive subgroup of admitted coefficients. Testing the coefficients on a prime-field basis is sufficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.Twins.Natural
open Matrix Parabolic Parabolic.Side Signed Detection Tensor Moving
universe v u t j
variable {G : Type u} [Group G] {I K : Type v} [Field K] [Fintype I] [DecidableEq I]
  {p m : ℕ} [Fact p.Prime] (ρ : G →* Matrix I I K)

variable {i j : I}

def parameters (h : i ≠ j) : AddSubgroup K where
  carrier := {x | ∃ g, ρ g = transvection i j x}
  zero_mem' := ⟨1,by rw [map_one,transvection_zero]⟩
  add_mem' := by
    rintro x y ⟨g,a⟩ ⟨t,b⟩
    exact ⟨g*t,by rw [map_mul,a,b,transvection_mul_transvection_same _ _ h]⟩
  neg_mem' := by
    rintro x ⟨g,a⟩
    have z := congrArg Matrix.transpose (reverse ρ h a)
    rw [transpose_transpose,transvection,transpose_add,transpose_one,transpose_single] at z
    exact ⟨g⁻¹,z⟩

open Module
variable [Module (ZMod p) K] [FiniteDimensional (ZMod p) K]

theorem parameters_full (h : i ≠ j)
    (basis : ∀ x ∈ Problem.linearBase p K, ∃ g, ρ g = transvection i j x) :
    ∀ x : K, ∃ g, ρ g = transvection i j x := by
  let D := (parameters ρ h).toZModSubmodule p
  have e : ⊤ ≤ D := by
    rw [← (finBasis (ZMod p) K).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact basis _ (List.mem_map.mpr ⟨t,List.mem_finRange _,rfl⟩)
  exact fun x => e (show x ∈ (⊤ : Submodule (ZMod p) K) from trivial)

end QIso.Twins.Natural
