import Quasigroup.ShiftAmbient
import Quasigroup.AdicPrime
import Quasigroup.ShiftPrimary

/-! The compatible-shift quotient receives e consecutive
prime layers and e times the supplied prime-field flag length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Action
open Tensor Gluing
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    {I : Type w} {R : Type r} [AddCommGroup R] {p e d : ℕ}

variable (P : Action G I A R)

open Adic
variable [Fact p.Prime] [Finite I] [Finite R]
    (z : I → R) (lands : ∀ g, P.error z g ∈ compatible P.L)
    (f : ℤ →+ R) (onto : Function.Surjective f) (kill : ∀ x : R, p^e • x = 0)
    {n b a : ℕ} {T : Set (Fin 3 → G)}

include onto kill in
omit [Fact p.Prime] in
theorem flags (h : PrimeFlags.{u,w,max w r} P.perm p T n b) (test : ∀ s ∈ T, P.passes s) :
    letI := P.linearAction
    letI := (P.descent z lands).act
    Stages G b (⊥ : AddSubgroup P.quotient) ⊤ (e*n) := by
  letI := Adic.perm P.perm R
  letI := P.linearAction
  letI := (P.descent z lands).act
  exact assemble P.perm (P.ambient z lands) f onto kill h
    (fun s m => P.triple_quotient (test s m) z lands)

include onto kill in
theorem small_flags [Finite A] (size : Nat.card A ≤ 2^a)
    (h : PrimeFlags.{u,w,max w r} P.perm p T n b)
    (tests : ∀ s ∈ T, Cross.Screen.{u,max w r} s p a) :
    letI := P.linearAction
    letI := (P.descent z lands).act
    Stages G b (⊥ : AddSubgroup P.quotient) ⊤ (e*n) :=
  P.flags z lands f onto kill h (fun s m => P.image_test kill size (tests s m))

include onto kill in
theorem primary_fallback :
    letI := P.linearAction
    letI := (P.descent z lands).act
    Stages G (p^Nat.card I) (⊥ : AddSubgroup P.quotient) ⊤ e := by
  letI := P.linearAction
  letI := (P.descent z lands).act
  simpa only [mul_one] using
    P.flags z lands f onto kill (full_price _ _ ∅) (by simp)

end QIso.Shifts.Action
