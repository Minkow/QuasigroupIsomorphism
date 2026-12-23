import Quasigroup.PlaneOperator
import Quasigroup.UniformParameter

/-! Certify both half-plane operators over the matrix field. Only
the order-three law uses the defining characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

namespace PlanarSL
open Matrix BlockTest BlockTest.Standard
variable [Field K] [Fintype I] {p : ℕ} {i j : I}

theorem minus_action (p : ℕ) (n : p ≠ 2) : quad K p = -1 := by
  apply LinearMap.ext
  intro x
  funext ⟨k,b⟩
  have e : rotation K p b = minus K := by
    cases b <;> simp [rotation,turn,n,inv_eq_of_mul_eq_one_left (twice K)]
  change ((rotation K p b).val *ᵥ fun l => x (l,b)) k = -(x (k,b))
  rw [e]
  change ((-1 : Matrix _ _ K) *ᵥ _) _ = _
  rw [neg_mulVec,one_mulVec]
  rfl

theorem trace (K : Type v) [Field K] :
    (cycle K).val * (cycle K).val + (cycle K).val + 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycle]

theorem rotation_eq (K : Type v) [Field K] (b : Bool) :
    (rotation K 2 b).val * (rotation K 2 b).val + (rotation K 2 b).val + 1 = 0 := by
  cases b
  · exact trace K
  change ((cycle K)⁻¹).val * ((cycle K)⁻¹).val + ((cycle K)⁻¹).val + 1 = 0
  have e : (cycle K)⁻¹ * (cycle K)⁻¹ = cycle K := by
    rw [←_root_.mul_inv_rev,←inv_eq_of_mul_eq_one_left (thrice K),inv_inv]
  rw [←SpecialLinearGroup.coe_mul,e,inv_eq_of_mul_eq_one_left (thrice K),
    SpecialLinearGroup.coe_mul,add_comm (cycle K).val]
  exact trace K

theorem cycle_action (n : (2:K) = 0) : quad K 2 * quad K 2 = quad K 2 + 1 := by
  have e (b : Bool) : (rotation K 2 b).val * (rotation K 2 b).val = (rotation K 2 b).val + 1 := by
    have t := rotation_eq K b
    rw [add_assoc,←eq_neg_iff_add_eq_zero] at t
    rw [t]
    apply neg_eq_of_add_eq_zero_right
    rw [←two_smul K,n,zero_smul]
  apply LinearMap.ext
  intro x
  funext ⟨k,b⟩
  let M := (rotation K 2 b).val
  let v := fun l => x (l,b)
  change (M *ᵥ M *ᵥ v) k = (M *ᵥ v) k + v k
  dsimp only [M]
  rw [mulVec_mulVec,e,add_mulVec,one_mulVec]
  rfl

theorem allowed (p : ℕ) [Fact p.Prime] [CharP K p] : Uniform.Admissible K (quad K p) := by
  by_cases h : p = 2
  · subst p
    have n : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
    exact .inr ⟨n,cycle_action n⟩
  left
  refine ⟨minus_action p h,fun e => ?_⟩
  have dvd := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using e)
  exact ((Nat.dvd_prime Nat.prime_two).mp dvd).elim (Fact.out : p.Prime).ne_one h

end PlanarSL
end QIso.Planes
