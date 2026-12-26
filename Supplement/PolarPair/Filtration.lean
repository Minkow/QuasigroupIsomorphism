import Supplement.PolarPair.Slide
import Mathlib.FieldTheory.Finite.Basic

/-!
# Lowering a three-step filtration

The square of the field order is an exponent
bound valid also in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

variable {S P : Submodule K V} {a b : V ≃ₗ[K] V}

structure Lowers (S P : Submodule K V) (g : V ≃ₗ[K] V) : Prop where
  fixes : ∀ v ∈ S, g v = v
  middle : ∀ v ∈ P, g v - v ∈ S
  outer : ∀ v, g v - v ∈ P

namespace Lowers

theorem one : Lowers S P 1 := by
  refine ⟨fun _ _ => rfl,fun v _ => ?_,fun v => ?_⟩ <;> simp

theorem stable (u : Lowers S P a) {v : V} (m : v ∈ P) : a v ∈ P := by
  exact (sub_add_cancel _ _ : a v - v + v = a v) ▸ P.add_mem (u.outer v) m

theorem mul (u : Lowers S P a) (v : Lowers S P b) : Lowers S P (a*b) := by
  refine ⟨fun x m => ?_,fun x m => ?_,fun x => ?_⟩
  · exact (congrArg a (v.fixes x m)).trans (u.fixes x m)
  · exact (sub_add_sub_cancel _ _ _ : a (b x) - b x + (b x - x) = a (b x) - x) ▸
      S.add_mem (u.middle _ (v.stable m)) (v.middle _ m)
  exact (sub_add_sub_cancel _ _ _ : a (b x) - b x + (b x - x) = a (b x) - x) ▸
    P.add_mem (u.outer _) (v.outer _)

theorem prod (l : List (V ≃ₗ[K] V)) (p : ∀ g ∈ l, Lowers S P g) : Lowers S P l.prod := by
  induction l with
  | nil => exact one
  | cons a l ih => exact (p a (List.mem_cons_self ..)).mul (ih fun _ t => p _ (List.mem_cons_of_mem _ t))

theorem period [Fintype K] {x : V} (p : a (a x - x) = a x - x) :
    (a ^ Fintype.card K) x = x := by
  have e (m : ℕ) : (a ^ m) x = x + m • (a x - x) := by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',LinearEquiv.mul_apply,ih,map_add,map_nsmul,p,succ_nsmul]
      abel
  rw [e,←Nat.cast_smul_eq_nsmul K,FiniteField.cast_card_eq_zero,zero_smul,add_zero]

theorem exponent [Fintype K] (u : Lowers S P a) : a ^ (Fintype.card K ^ 2) = 1 := by
  have q (j : ℕ) : Lowers S P (a ^ j) := by
    induction j with
    | zero => rw [pow_zero]; exact one
    | succ n ih => rw [pow_succ]; exact ih.mul u
  rw [sq,pow_mul]
  apply LinearEquiv.ext
  intro x
  exact period (period (u.fixes _ (u.middle _ ((q (Fintype.card K)).outer x))))

end Lowers

end QIso.Supplement.PolarPair
