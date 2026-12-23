import Quasigroup.CrossSpan
import Quasigroup.ShortAnswer

/-! Count additive endomorphisms by evaluations on a short
generating list. The exponent condition descends to every fixed subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

structure Small (M : Type*) [AddCommGroup M] (l a : ℕ) : Prop where
  kills : ∀ x : M, l • x = 0
  size : Nat.card M ≤ 2^a

namespace Small
variable (h : Small M l a)
include h

theorem weaken (e : a ≤ b) : Small M l b :=
  ⟨h.kills,h.size.trans (Nat.pow_le_pow_right (by decide) e)⟩

theorem part [Finite M] (U : AddSubgroup M) : Small U l a :=
  ⟨fun x => Subtype.ext (h.kills x.val),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans h.size⟩

open Short
variable [Finite M]

theorem generators : ∃ L : List (Multiplicative M), groupOf L = ⊤ ∧ L.length ≤ a := by
  obtain ⟨L,_,t,w⟩ := Short.subset (Set.univ : Set (Multiplicative M))
  rw [Subgroup.closure_univ] at t w
  rw [Subgroup.card_top,Nat.card_congr Multiplicative.toAdd] at w
  exact ⟨L,t,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (w.trans h.size)⟩

theorem end_size : Small (End M) l (a*a) := by
  obtain ⟨L,hL,n⟩ := h.generators
  let ev : End M → Fin L.length → M := fun f i => f (L.get i).toAdd
  have inj : Function.Injective ev := by
    intro f g e
    have le : groupOf L ≤ (AddMonoidHom.toMultiplicative f).eqLocus
        (AddMonoidHom.toMultiplicative g) := by
      apply (Subgroup.closure_le _).mpr
      intro x m
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (show x ∈ L from m)
      exact Multiplicative.toAdd.injective (congrFun e i)
    rw [hL] at le
    exact AddMonoidHom.ext fun x => congrArg Multiplicative.toAdd
      (show AddMonoidHom.toMultiplicative f (Multiplicative.ofAdd x) =
        AddMonoidHom.toMultiplicative g (Multiplicative.ofAdd x) from le (mem_top _))
  constructor
  · intro f
    apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.nsmul_apply]
    exact h.kills _
  refine (Nat.card_le_card_of_injective ev inj).trans ?_
  rw [Nat.card_fun,Nat.card_fin,pow_mul]
  exact (Nat.pow_le_pow_left h.size _).trans (Nat.pow_le_pow_right (pow_pos (by decide) _) n)

end Small

end QIso.Cross
