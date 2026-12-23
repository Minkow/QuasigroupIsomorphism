import Quasigroup.GradedJacobi
import Mathlib.Algebra.Group.End

/-! Additive readings are defined on ambient representatives. No
choice of representatives for a section is used by the identities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

variable {H : Subgroup G} [H.Normal] {i j k n s : ℕ}

variable {M : Type v} [AddCommGroup M] {f : G → M}

structure Read (H : Subgroup G) (n : ℕ) (f : G → M) : Prop where
  mul : ∀ {x y}, x ∈ level H n → y ∈ level H n → f (x*y) = f x + f y
  kill : ∀ {x}, x ∈ level H (n+1) → f x = 0

namespace Read
variable (r : Read H n f)
include r

omit [H.Normal] in
theorem one : f 1 = 0 := r.kill (Subgroup.one_mem _)

omit [H.Normal] in
theorem inv (a : x ∈ level H n) : f x⁻¹ = - f x := by
  apply eq_neg_of_add_eq_zero_left
  rw [←r.mul (Subgroup.inv_mem _ a) a,inv_mul_cancel,r.one]

omit [H.Normal] in
theorem compatible (a : x ∈ level H n) (b : y ∈ level H n)
    (e : x / y ∈ level H (n+1)) : f x = f y := by
  have q := r.kill e
  rw [div_eq_mul_inv,r.mul a (Subgroup.inv_mem _ b),r.inv b,←sub_eq_add_neg] at q
  exact sub_eq_zero.mp q

theorem congr (a : x ∈ level H n) (b : y ∈ level H n)
    (e : modNext H n x = modNext H n y) : f x = f y :=
  r.compatible a b (QuotientGroup.eq_iff_div_mem.mp e)

omit [H.Normal] in
theorem on_closure {D : Set G} (inside : ∀ x ∈ D, x ∈ level H n)
    (P : AddSubgroup M) (good : ∀ x ∈ D, f x ∈ P) {y : G} (m : y ∈ closure D) :
    f y ∈ P := by
  have le : closure D ≤ level H n := (Subgroup.closure_le _).mpr fun _ => inside _
  induction m using Subgroup.closure_induction with
  | mem x h => exact good x h
  | one => rw [r.one]; exact P.zero_mem
  | mul x y a b p q => rw [r.mul (le a) (le b)]; exact P.add_mem p q
  | inv x a p => rw [r.inv (le a)]; exact P.neg_mem p

omit [H.Normal] in
theorem after {N : Type w} [AddCommGroup N] (a : M →+ N) :
    Read H n (fun x => a (f x)) where
  mul u v := by rw [r.mul u v,map_add]
  kill u := by rw [r.kill u,map_zero]

end Read

end QIso.Weighted
