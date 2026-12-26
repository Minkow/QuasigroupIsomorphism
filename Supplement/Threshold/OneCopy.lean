import Supplement.Normalizer.Implementers

/-!
# A restriction with multiplicity one

Transport through the actual additive inclusion. All ambient
operators become implementers on the summand, and the centralizer
injects into the nonzero scalars.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
open Implementer
variable {P V U D : Type v} [Group P] [AddCommGroup V] [AddCommGroup U] [Field D] [Module D U]
  {π : P →* AddAut V} {R : Subgroup P} [R.Normal] {ρ : R →* AddAut U}
  (mono : Function.Injective π) (e : U ≃+ V) (hit : ∀ g x, e (ρ g x) = π g.val (e x))

def pull (π : P →* AddAut V) (a : P) : AddAut U :=
  e.trans ((π a).trans e.symm)

theorem apply_pull (a : P) (x : U) : e (pull e π a x) = π a (e x) :=
  e.apply_symm_apply _

include mono in
theorem pull_inj : Function.Injective (pull e π) := by
  intro a b h
  apply mono
  apply AddEquiv.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [←apply_pull e,←apply_pull e,h]

include hit in
theorem realizes (a : P) : Implementer.Realizes ρ (pull e π a) := by
  refine ⟨MulAut.conjNormal a,fun g x => e.injective ?_⟩
  rw [apply_pull,hit,hit,apply_pull]
  change (π a * π g.val) (e x) = (π (MulAut.conjNormal a g).val * π a) (e x)
  rw [←map_mul,←map_mul,MulAut.conjNormal_apply,inv_mul_cancel_right]

include mono hit
theorem bound [Finite U] : Nat.card P ≤ Nat.card (Additive ρ) := by
  apply Nat.card_le_card_of_injective
    (fun a => (⟨pull e π a,realizes e hit a⟩ : Additive ρ))
  exact fun _ _ h => pull_inj mono e (congrArg Subtype.val h)

omit [R.Normal] in
theorem scalars [Finite D] [Nontrivial U] (d : Dense ρ D) :
    Nat.card (centralizer (R : Set P)) ≤ Nat.card Dˣ := by
  have unit (a : centralizer (R : Set P)) : ∃ c : Dˣ, ∀ x, pull e π a.val x = c.val • x := by
    have t (g : R) (x : U) : pull e π a.val (ρ g x) = ρ g (pull e π a.val x) := by
      apply e.injective
      rw [apply_pull,hit,hit,apply_pull]
      change (π a.val * π g.val) (e x) = (π g.val * π a.val) (e x)
      rw [←map_mul,←map_mul,mem_centralizer_iff.mp a.property g.val g.property]
    obtain ⟨c,h⟩ := scalar d (pull e π a.val).toAddMonoidHom t
    obtain ⟨x,n⟩ := exists_ne (0 : U)
    have k : c ≠ 0 := by
      intro z
      have l := h x
      rw [z,zero_smul] at l
      exact n ((pull e π a.val).injective (l.trans (map_zero _).symm))
    exact ⟨Units.mk0 c k,h⟩
  choose c h using unit
  apply Nat.card_le_card_of_injective c
  intro x y t
  exact Subtype.ext (pull_inj mono e (AddEquiv.ext fun v => by rw [h,h,t]))

end Threshold
end QIso.Supplement
