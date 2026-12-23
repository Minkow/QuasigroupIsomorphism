import Quasigroup.LatinDetermine
import Quasigroup.LatinAnswer

/-! A normalized source with j extra generators encodes every autotopism by the role permutation, two origins and j symbols. The identity of the loop costs no extra symbol. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {n : ℕ}
variable {σ τ : Roles} {p q : Labels α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)
namespace Mode
variable (m : Mode) (C : Provider α)

include d a in
theorem bound : ∃ j : ℕ, 2^j ≤ Fintype.card α ∧
    Nat.card (m.aut P) ≤ 6*((Fintype.card α)^2*(Fintype.card α)^j) := by
  obtain ⟨J,full,k⟩ := (normalized d P a).root_count {P.mul a.1 a.2}
  simp only [card_singleton,mul_one] at k
  have w (f : m.aut P) : ∃ σ, ∃ p, Valid P P σ p ∧ act σ p = f.val := by
    obtain ⟨σ,_,p,h,e⟩ := (show m.Rel P P f.val from f.property)
    exact ⟨σ,p,h,e⟩
  choose σ p h e using w
  let code (f : m.aut P) : Roles × (α × α) × (↥J → α) :=
    (σ f,land a (p f),fun j => p f 2 j.val)
  have injective : Function.Injective code := by
    intro f g eq
    obtain ⟨r,s⟩ := Prod.mk.inj eq
    obtain ⟨v,z⟩ := Prod.mk.inj s
    have t := determines d P P a full (h f) (r.symm ▸ h g : Valid P P (σ f) (p g))
      v (fun i hi => congrFun z ⟨i,hi⟩)
    apply Subtype.ext
    rw [← e,← e,r,t]
  refine ⟨J.card,k,(Nat.card_le_card_of_injective code injective).trans ?_⟩
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_fun,
    Nat.card_perm,Nat.card_fin,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_coe,pow_two]
  exact le_rfl

end Mode

end QIso.Latin

