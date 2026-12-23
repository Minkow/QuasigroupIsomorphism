import Quasigroup.GroundRoots

/-! Two linear tests decide whether a finite commutative algebra
is a field. Periodicity is used only for the proof. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CommutativeScan
open Module Polynomial
universe u v w t
variable {F : Type u} [Field F] [Finite F] {B : Type v} [CommRing B] [Algebra F B]

def power (F B : Type*) [Field F] [Finite F] [CommRing B] [Algebra F B] : End F B :=
  letI := Fintype.ofFinite F
  (FiniteField.frobeniusAlgHom F B).toLinearMap

theorem raised (x : B) : power F B x = x ^ Nat.card F := by
  letI := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  rfl

variable [Finite B]

theorem periodic (inj : Function.Injective (power F B)) (x : B) :
    ∃ n : ℕ, x^(n+2) = x := by
  let e : Equiv.Perm B := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  let l := Nat.card (Equiv.Perm B)
  have eq : ∀ k, (e^k) x = x^(Nat.card F ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' e,Equiv.Perm.mul_apply,ih,pow_succ,pow_mul]
      exact raised _
  have t := eq l
  rw [show e^l = 1 from pow_card_eq_one',Equiv.Perm.one_apply] at t
  have a : 1 < Nat.card F ^ l := Nat.one_lt_pow Nat.card_pos.ne' Finite.one_lt_card
  exact ⟨Nat.card F ^ l - 2,by rw [Nat.sub_add_cancel a,← t]⟩

omit [Finite B] in
theorem support {x : B} (ne : x ≠ 0) {n : ℕ} (cycle : x^(n+2) = x) :
    x^(n+1) ≠ 0 ∧ IsIdempotentElem (x^(n+1)) := by
  rw [pow_succ] at cycle
  constructor
  · exact fun h => ne (by rw [h,zero_mul] at cycle; exact cycle.symm)
  change x^(n+1) * x^(n+1) = x^(n+1)
  rw [pow_succ' x n,← mul_assoc,← pow_succ' x n,cycle,pow_succ']

def small (F B : Type*) [Field F] [Finite F] [CommRing B] [Algebra F B] :=
  ∀ x : B, power F B x = x → x ∈ Set.range (algebraMap F B)

theorem field [Nontrivial B] (inj : Function.Injective (power F B)) (only : small F B) :
    IsField B := by
  refine ⟨⟨0,1,zero_ne_one⟩,mul_comm,?_⟩
  intro x ne
  obtain ⟨n,h⟩ := periodic inj x
  obtain ⟨nz,idem⟩ := support ne h
  obtain ⟨c,hc⟩ := only (x^(n+1)) (by rw [raised,idem.pow_eq Nat.card_pos.ne'])
  have nc : c ≠ 0 := fun t => nz (hc.symm.trans (t ▸ map_zero _))
  exact ⟨x^n * algebraMap F B c⁻¹,by
    rw [← mul_assoc,← pow_succ',← hc,← map_mul,mul_inv_cancel₀ nc,map_one]⟩

end QIso.CommutativeScan
