import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.RingTheory.Jacobson.Ideal
import Quasigroup.NilIdeal

/-! In a finite ring the Jacobson radical is exactly the greatest
nil two-sided ideal. A repeated power gives a direct proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Congruence.Filtration
universe u
variable {R : Type u} [Ring R]

abbrev jac (R : Type u) [Ring R] : TwoSidedIdeal R := (Ring.jacobson R).toTwoSided

theorem mem_jac (x : R) : x ∈ jac R ↔ x ∈ Ring.jacobson R := by
  simp [jac]

theorem witness (x : R) : x ∈ jac R ↔ ∀ y : R, ∃ z, z * (1+y*x) = 1 := by
  rw [mem_jac,← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  simp only [Ideal.mem_bot,sub_eq_zero,mul_add,mul_one,← mul_assoc,add_comm]

theorem le_jac (I : TwoSidedIdeal R) (nil : ∀ x ∈ I, IsNilpotent x) : I ≤ jac R :=
  fun x hx => (witness x).mpr (fun y =>
    (nil _ (I.mul_mem_left y x hx)).isUnit_one_add.exists_left_inv)

variable [Finite R]

theorem jac_nil {x : R} (h : x ∈ jac R) : IsNilpotent x := by
  obtain ⟨m,n,l,e⟩ : ∃ m n : ℕ, m < n ∧ x^m = x^n := by
    obtain ⟨a,b,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => x^i)
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨a,b,h,eq⟩
    exact ⟨b,a,h,eq.symm⟩
  obtain ⟨z,hz⟩ := (witness x).mp h (-(x^(n-m-1)))
  have t : (1+ -(x^(n-m-1))*x)*x^m = 0 := by
    rw [neg_mul,← pow_succ,add_mul,one_mul,neg_mul,← pow_add,
      show n-m-1+1+m = n by omega,← e,add_neg_cancel]
  exact ⟨m,by simpa only [← mul_assoc,hz,one_mul,mul_zero] using congrArg (z * ·) t⟩

theorem jac_max (x : R) : x ∈ jac R ↔ ∀ a b : R, IsNilpotent (a*x*b) := by
  refine ⟨fun h _ _ => jac_nil ((jac R).mul_mem_right _ _ ((jac R).mul_mem_left _ _ h)),?_⟩
  intro h
  rw [witness]
  intro y
  have t := h y 1
  rw [mul_one] at t
  exact t.isUnit_one_add.exists_left_inv

theorem jac_star [StarRing R] : Stable (jac R) := by
  intro x hx
  rw [jac_max]
  intro a b
  obtain ⟨i,t⟩ := (jac_max x).mp hx (star b) (star a)
  have z := congrArg star t
  rw [star_pow,star_mul,star_mul,star_star,star_star,star_zero,← mul_assoc] at z
  exact ⟨i,z⟩

theorem length (R : Type u) [Ring R] [Finite R] :
    ∃ i, power (jac R) i = ⊥ ∧ i ≤ Nat.log2 (Nat.card R) :=
  from_nil (jac R) (fun _ => jac_nil)

end QIso.DirectRadical
