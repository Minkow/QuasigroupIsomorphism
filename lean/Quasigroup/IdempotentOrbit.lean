import Quasigroup.QuotientMaps

/-! A direct dimension argument using one diagonal matrix unit.
It does not use the classification of simple modules. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Module
universe u v w s
variable {R : Type u} [Ring R] {F : Type v} [Field F] {T : Type w}
    [AddCommGroup T] [Module F T] [Finite T] (act : R →+* End F T)
    (faithful : Function.Injective act)
include faithful

theorem moves {B : Type s} [Ring B] (π : R →+* B) (onto : Function.Surjective π)
    (e : B) (idem : e*e = e) (ne : e ≠ 0) :
    ∃ v : T, ∀ a, π a = e → act a v ≠ 0 := by
  by_contra! h
  have kill (s : Finset T) : ∃ a, π a = e ∧ ∀ w ∈ s, act a w = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := onto e
      exact ⟨a,ha,by simp⟩
    | @insert v s _ ih =>
      obtain ⟨a,ha,k⟩ := ih
      obtain ⟨b,hb,t⟩ := h (act a v)
      refine ⟨b*a,by rw [map_mul,ha,hb,idem],?_⟩
      intro w hw
      rw [map_mul,End.mul_apply]
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact t
      rw [k w hw,map_zero]
  letI := Fintype.ofFinite T
  obtain ⟨a,ha,h0⟩ := kill Finset.univ
  have z : a = 0 := faithful (by rw [map_zero]; exact LinearMap.ext fun w => h0 w (Finset.mem_univ _))
  exact ne (ha.symm.trans (z ▸ map_zero π))

theorem column_size {K : Type s} [Field K] {d : ℕ} [NeZero d]
    (π : R →+* Matrix (Fin d) (Fin d) K) (onto : Function.Surjective π) :
    Nat.card K ^ d ≤ Nat.card T := by
  let e : Matrix (Fin d) (Fin d) K := Matrix.single 0 0 1
  have idm : e*e = e := by simp [e,Matrix.single_mul_single_same]
  have ne : e ≠ 0 := fun he => by
    have t := congrArg (fun M : Matrix (Fin d) (Fin d) K => M 0 0) he
    simp [e] at t
  obtain ⟨v,hv⟩ := moves act faithful π onto e idm ne
  obtain ⟨b,hb⟩ := onto e
  let A (x : Fin d → K) : Matrix (Fin d) (Fin d) K := Matrix.of fun i _ => x i
  choose r hr using fun x => onto (A x)
  have inj : Function.Injective (fun x => act (r x*b) v) := by
    intro x y he
    change act (r x*b) v = act (r y*b) v at he
    ext i
    by_contra h
    obtain ⟨a,ha⟩ := onto (Matrix.single 0 i (x i - y i)⁻¹)
    apply hv (a*(r x-r y)*b)
    · rw [map_mul,map_mul,map_sub,ha,hb,hr,hr]
      unfold e
      rw [Matrix.single_mul_mul_single,Matrix.sub_apply]
      change Matrix.single _ _ ((x i-y i)⁻¹*(x i-y i)*1) = _
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr h),mul_one]
    · rw [mul_assoc,sub_mul,map_mul,End.mul_apply,map_sub,LinearMap.sub_apply,he,sub_self,map_zero]
  simpa only [Nat.card_fun,Nat.card_fin] using Nat.card_le_card_of_injective _ inj

end QIso.DirectRadical

namespace QIso.DirectRadical
open Module
variable {R : Type*} [Ring R] {F : Type*} [Field F] [Finite F] {T : Type*}
    [AddCommGroup T] [Module F T] [Finite T] [FiniteDimensional F T]
    (act : R →+* End F T) (faithful : Function.Injective act)
include faithful

theorem component_bound (D : Presentation R) (i : Fin D.count) [Module F (D.K i)]
    [FiniteDimensional F (D.K i)] :
    D.size i * finrank F (D.K i) ≤ finrank F T := by
  have c := column_size act faithful (D.entry i) (D.covers i)
  rw [Module.natCard_eq_pow_finrank (K := F) (V := D.K i),
    Module.natCard_eq_pow_finrank (K := F) (V := T),← pow_mul,mul_comm] at c
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp c

end QIso.DirectRadical
