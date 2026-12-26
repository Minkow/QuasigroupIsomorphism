import Supplement.LowPolar.Detect

/-!
# Counting fixed scalars by two additive traces

The trace of x and that of ax determine x when a is moved.
This works over every characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

open Hyperbolic Parabolic

abbrev fixedUnits (s : Shape K) := (divU s).ker

theorem from_fixed (s : Shape K) :
    Nat.card {x : K // s.σ x = x} ≤ Nat.card (fixedUnits s) + 1 := by
  letI := Fintype.ofFinite (fixedUnits s)
  let val : Option (fixedUnits s) → K := fun b => b.elim 0 (fun a => a.val.val)
  have p (b) : s.σ (val b) = val b := by
    cases b with
    | none => exact map_zero _
    | some a => exact (divU_iff _ _).mp a.property
  let f (b) : {x : K // s.σ x = x} := ⟨val b,p b⟩
  have r : Function.Surjective f := by
    rintro ⟨x,h⟩
    by_cases u : x = 0
    · subst x
      exact ⟨none,rfl⟩
    exact ⟨some ⟨Units.mk0 x u,(divU_iff _ _).mpr h⟩,rfl⟩
  have t := Nat.card_le_card_of_surjective f r
  rwa [Nat.card_eq_fintype_card (α := Option _),Fintype.card_option,
    ←Nat.card_eq_fintype_card] at t

theorem field_size (s : Shape K) (l : ∀ x, s.σ x = x) :
    Nat.card K ≤ Nat.card (fixedUnits s) + 1 := by
  let f (x : K) : {x : K // s.σ x = x} := ⟨x,l x⟩
  exact (Nat.card_le_card_of_injective f (fun _ _ h => congrArg Subtype.val h)).trans
    (from_fixed s)

theorem field_square (s : Shape K) : Nat.card K ≤ (Nat.card (fixedUnits s) + 1)^2 := by
  by_cases t : Twisted s
  · obtain ⟨a,h⟩ := t
    let u (x : K) : {x : K // s.σ x = x} :=
      ⟨x+s.σ x,by rw [map_add,s.invol,add_comm]⟩
    let f (x : K) := (u x,u (a*x))
    have inj : Function.Injective f := by
      intro x y e
      have r : x+s.σ x = y+s.σ y := congrArg (fun z => z.1.val) e
      have l : a*x+s.σ (a*x) = a*y+s.σ (a*y) := congrArg (fun z => z.2.val) e
      rw [map_mul,map_mul] at l
      apply mul_left_cancel₀ (sub_ne_zero.mpr h)
      linear_combination s.σ a * r - l
    have b := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod,←sq] at b
    exact b.trans (Nat.pow_le_pow_left (from_fixed s) 2)
  unfold Twisted at t
  push_neg at t
  exact (field_size s t).trans (Nat.le_self_pow (by decide) _)

end QIso.Supplement.LowPolar
