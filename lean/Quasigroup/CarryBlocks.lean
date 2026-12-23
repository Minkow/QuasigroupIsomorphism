import Quasigroup.FollowFaithful
import Quasigroup.MassConversion

/-! A family of stable sets can be charged by the number of points determining each restriction. The sets may overlap, and their union need not contain every point. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}

structure Blocks (ι : Type v) (f : G →* Perm α) (k : ℕ) where
  part : ι → Set α
  stable : ∀ g i x, f g x ∈ part i ↔ x ∈ part i
  roots : ∀ i, ∃ R : Finset α, R.card ≤ k ∧ ∀ g h,
    Set.EqOn (f g) (f h) ↑R → Set.EqOn (f g) (f h) (part i)
  full : ∀ g, (∀ i, ∀ x ∈ part i, f g x = x) → g = 1

namespace Blocks
variable {ι : Type v} {f : G →* Perm α} (D : Blocks ι f k)

def motion (i : ι) : G →* Perm ↥(D.part i) where
  toFun g := (f g).subtypePerm (p := (· ∈ D.part i)) (D.stable g i)
  map_one' := by ext; change f 1 _ = _; rw [map_one]; rfl
  map_mul' g h := by ext; change f (g*h) _ = _; rw [map_mul]; rfl

theorem few [Nonempty α] (i : ι) :
    Nat.card (D.motion i).range ≤ (Fintype.card α)^k := by
  obtain ⟨R,t,h⟩ := D.roots i
  choose u v using (D.motion i).rangeRestrict_surjective
  let code := fun (g : (D.motion i).range) (x : ↥R) => f (u g) x
  have inj : Function.Injective code := by
    intro g l e
    have known : Set.EqOn (f (u g)) (f (u l)) ↑R := fun x w => congrFun e ⟨x,w⟩
    exact (v g).symm.trans ((show (D.motion i).rangeRestrict (u g) =
      (D.motion i).rangeRestrict (u l) from Subtype.ext
        (Equiv.ext fun x => Subtype.ext (h _ _ known x.property))).trans (v l))
  have a := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α := α),
    Nat.card_eq_fintype_card (α := ↥R),Fintype.card_coe] at a
  exact a.trans (Nat.pow_le_pow_right Fintype.card_pos t)

end Blocks

end QIso.Carry

