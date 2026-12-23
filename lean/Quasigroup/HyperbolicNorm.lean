import Quasigroup.HyperbolicPhase

/-! Surjectivity of the finite field norm follows from two kernel counts. Neither a primitive element nor its discrete logarithm is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {s : Shape K}

theorem norm_kernel (t : Twisted s) : (normU s).ker = (divU s).range := by
  apply le_antisymm
  · intro x m
    obtain ⟨y,n,a⟩ := phase_element t _ ((normU_iff s x).mp m)
    refine ⟨Units.mk0 y n,Units.ext ?_⟩
    rw [divU_val,Units.val_mk0,div_eq_iff ((map_ne_zero s.σ).mpr n),a]
  rintro _ ⟨x,rfl⟩
  rw [normU_iff,divU_val,map_div₀,s.invol,div_mul_div_comm,mul_comm]
  exact div_self (mul_ne_zero ((map_ne_zero s.σ).mpr x.ne_zero) x.ne_zero)

theorem norm_range [Finite K] (t : Twisted s) : (normU s).range = (divU s).ker := by
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨x,rfl⟩
    rw [divU_iff,normU_val,map_mul,s.invol,mul_comm]
  have h := (normU s).ker.card_mul_index
  have d := (divU s).ker.card_mul_index
  rw [Subgroup.index_ker,norm_kernel t] at h
  rw [Subgroup.index_ker,mul_comm] at d
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos (d.trans h.symm)).le

theorem norm_onto [Finite K] (t : Twisted s) {a : K} (nz : a ≠ 0) (f : s.σ a = a) :
    ∃ b : K, b ≠ 0 ∧ b * s.σ b = a := by
  have u : Units.mk0 a nz ∈ (normU s).range := by
    rw [norm_range t,divU_iff]
    exact f
  obtain ⟨x,e⟩ := u
  exact ⟨x,x.ne_zero,by rw [←normU_val,e,Units.val_mk0]⟩

end QIso.Hyperbolic

