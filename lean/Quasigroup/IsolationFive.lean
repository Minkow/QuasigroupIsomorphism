import Quasigroup.IsolationDiagonal
import Mathlib.Data.ZMod.Basic

/-! The same A5 acts faithfully on five letters over both fields. The example meets every projection and solubility condition but fails the required representation gap. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

namespace Example

def color (l : ℕ) : Five →* AddAut (Fin 5 → ZMod l) where
  toFun g := {
    toFun v i := v (g.val⁻¹ i)
    invFun v i := v (g.val i)
    left_inv v := funext fun i => by simp
    right_inv v := funext fun i => by simp
    map_add' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sees (l : ℕ) [Fact l.Prime] : Function.Injective (color l) := by
  intro g h e
  apply Subtype.ext
  apply inv_injective
  apply Equiv.ext
  intro i
  let v : Fin 5 → ZMod l := Pi.single (g.val⁻¹ i) 1
  have k : v (g.val⁻¹ i) = v (h.val⁻¹ i) := congrArg (fun f : AddAut _ => f v i) e
  by_contra n
  rw [show v (g.val⁻¹ i) = 1 from Pi.single_eq_same _ _,
    show v (h.val⁻¹ i) = 0 from Pi.single_eq_of_ne (Ne.symm n) _] at k
  exact one_ne_zero k

theorem small (l : ℕ) [Fact l.Prime] (b : l^5 ≤ 256) :
    Small (Fin 5 → ZMod l) l 8 := by
  constructor
  · intro v
    ext i
    rw [Pi.smul_apply,Pi.zero_apply,← Nat.cast_smul_eq_nsmul (ZMod l),
      CharP.cast_eq_zero (ZMod l) l,zero_smul]
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  exact b

def prime : Bool → ℕ
  | false => 2
  | true => 3

theorem visible (i : Bool) : (duplicate Five i).Visible (prime i) 8 := by
  haveI : Fact (prime i).Prime := ⟨by cases i <;> decide⟩
  exact ⟨_,inferInstance,inferInstance,small (prime i) (by cases i <;> decide),_,
    Projection.additive_faithful (sees (prime i))⟩

theorem gap_needed :
    Perfect (⊤ : Subgroup Five) ∧
      (∀ i j, i ≠ j → Nat.Coprime (prime i) (prime j)) ∧
      (∀ i, (duplicate Five i).Visible (prime i) 8) ∧
      original (duplicate Five) = ⊥ ∧ (∀ i, (duplicate Five i).q.ker = ⊥) ∧
      ¬ Function.Surjective (combined (duplicate Five)) :=
  ⟨perfect,by decide,visible,(kernel _).1,(kernel _).2,lost⟩

end Example

end QIso.Isolation

