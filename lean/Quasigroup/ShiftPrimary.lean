import Quasigroup.ShiftWords
import Quasigroup.SmallScreen

/-! At a primary modulus the translation image is a p-group
of order bounded by the original translation group, even for CRT inputs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Action
open Tensor Gluing
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    {I : Type w} {R : Type r} [AddCommGroup R] {p e d : ℕ}

variable (P : Action G I A R)

variable [Fact p.Prime] [Finite I] [Finite R] {b : ℕ} {s : Fin 3 → G}

omit [Finite I] [Finite R] [Fact p.Prime] in
theorem image_primary (h : ∀ x : R, p^e • x = 0) :
    IsPGroup p (Multiplicative P.translations) := by
  intro x
  refine ⟨e,?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  exact Subtype.ext (Subtype.ext (funext fun i => h (x.toAdd.val.val i)))

theorem image_test [Finite A] (h : ∀ x : R, p^e • x = 0)
    (size : Nat.card A ≤ 2^b) (t : Cross.Screen.{u,max w r} s p b) : P.passes s := by
  letI := P.imageAction
  obtain ⟨d,a⟩ := IsPGroup.iff_card.mp (P.image_primary h)
  rw [Nat.card_congr Multiplicative.toAdd] at a
  exact t a (P.place_size.trans size) (additiveRep G P.translations)

theorem quotient_test [Finite A] (h : ∀ x : R, p^e • x = 0)
    (size : Nat.card A ≤ 2^b) (t : Cross.Screen.{u,max w r} s p b)
    (z : I → R) (lands : ∀ g, P.error z g ∈ compatible P.L) :
    letI := P.linearAction
    letI := (P.descent z lands).act
    wordAct P.quotient s [0,1,2] = 0 :=
  P.triple_quotient (P.image_test h size t) z lands

end QIso.Shifts.Action
