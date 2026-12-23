import Supplement.SemilinearDual
import Supplement.ScalarCenter
import Quasigroup.TrimPolar

/-!
# Composing linear, field and graph actions

The two possible transports are closed under multiplication. Evaluation
identifies the double contragredient with the original module, so two
graph steps give a direct step. Finiteness gives closure under inverses.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup
universe v
variable {K U V G : Type v} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [Group G]

def Realizes (ρ : G →* (V ≃ₗ[K] V)) (α : MulAut (G ⧸ center G)) : Prop :=
  Carries ρ ρ α ∨ Carries (contragredient ρ) ρ α

namespace Realizes
variable [FiniteDimensional K V] {ρ : G →* (V ≃ₗ[K] V)} {α β : MulAut (G ⧸ center G)}

theorem mul (h : Realizes ρ β) (k : Realizes ρ α) : Realizes ρ (β*α) := by
  rcases h with h|h <;> rcases k with k|k
  · exact Or.inl (h.comp k)
  · exact Or.inr (h.comp k)
  · exact Or.inr (h.comp k.dual)
  have t := (h.comp k.dual).comp (Carries.bidual ρ)
  rw [mul_one] at t
  exact Or.inl t

def subgroup [Finite G] (ρ : G →* (V ≃ₗ[K] V)) : Subgroup (MulAut (G ⧸ center G)) where
  carrier := {α | Realizes ρ α}
  one_mem' := Or.inl (Carries.id ρ)
  mul_mem' := fun h k => mul h k
  inv_mem' := by
    intro a ha
    have powers (n : ℕ) : Realizes ρ (a^n) := by
      induction n with
      | zero => rw [pow_zero]; exact Or.inl (Carries.id ρ)
      | succ n ih => rw [pow_succ]; exact ih.mul ha
    change Realizes ρ a⁻¹
    have e : a ^ (orderOf a - 1) = a⁻¹ := by
      rw [pow_sub a (orderOf_pos a),pow_orderOf_eq_one,one_mul,pow_one]
    rw [←e]
    exact powers _

end Realizes

variable {T : Subgroup (V ≃ₗ[K] V)}

theorem Carries.lines {ρ : T →* (U ≃ₗ[K] U)} {α : MulAut (T ⧸ center T)}
    (h : Carries ρ T.subtype α) (s : Separates T) : OnLines ρ T.subtype α := by
  obtain ⟨C,c⟩ := h
  refine ⟨C.field,C.e,C.scale,fun a b ab x => ?_⟩
  obtain ⟨k,ak,t⟩ := c a
  obtain ⟨r,eq⟩ := (s.quotient_iff k b).mp (ak.symm.trans ab)
  exact ⟨r,(t x).trans (eq (C.e x))⟩

theorem realizes_of_generators [Finite V]
    {A : Set (MulAut (T ⧸ center T))} (gen : Subgroup.closure A = ⊤)
    (h : ∀ β ∈ A, Realizes T.subtype β) : ∀ β, Realizes T.subtype β := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Finite (V ≃ₗ[K] V) := Trim.finite_aut
  have le : Subgroup.closure A ≤ Realizes.subgroup T.subtype := (Subgroup.closure_le _).mpr
    (fun β t => h β t)
  rw [gen] at le
  intro β
  exact le (Subgroup.mem_top β)

end QIso.Supplement
