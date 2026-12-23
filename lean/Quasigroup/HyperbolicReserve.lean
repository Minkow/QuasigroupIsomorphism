import Quasigroup.HyperbolicAlign

/-! After an elementary correction one can arrange support inside either of two complementary blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {A B : Set I}

theorem reserve_fix (e : Safe s g) (C : Finset I) (big : C.card + 9 ≤ Fintype.card I) :
    ∃ h ∈ elementaryGroup s I, Holds (↑C) (h*g) := by
  induction C using Finset.induction_on with
  | empty => exact ⟨1,(elementaryGroup s I).one_mem,by simp [Holds]⟩
  | @insert i C n ih =>
    rw [Finset.card_insert_of_notMem n] at big
    obtain ⟨u,m,d⟩ := ih (by omega)
    have room (A : Set I) (ha : A = ↑C) : 8 < Fintype.card (↥(Aᶜ : Set I)) := by
      rw [Fintype.card_compl_set,←Nat.card_eq_fintype_card (α := ↥A),ha]
      have h : Nat.card (↥(↑C : Set I)) = C.card := by
        change Nat.card ↥C = _
        rw [Nat.card_eq_fintype_card,Fintype.card_coe]
      rw [h]
      omega
    obtain ⟨v,p,f⟩ := next ((safe m).mul e) d (i := i) n (room _ rfl)
    refine ⟨v*u,(elementaryGroup s I).mul_mem p m,?_⟩
    rwa [Finset.coe_insert,mul_assoc]

theorem opposite_blocks (e : Safe s g) (f : Safe s h) (r : 18 ≤ Fintype.card I) :
    ∃ u ∈ elementaryGroup s I, ∃ v ∈ elementaryGroup s I, Commute (u*g) (v*h) := by
  obtain ⟨C,_,n⟩ := Finset.exists_subset_card_eq
    (show 9 ≤ (Finset.univ : Finset I).card by rw [Finset.card_univ]; omega)
  obtain ⟨u,m,a⟩ := reserve_fix e C (by omega)
  obtain ⟨v,k,b⟩ := reserve_fix f Cᶜ (by rw [Finset.card_compl]; omega)
  rw [Finset.coe_compl] at b
  exact ⟨u,m,v,k,a.comm b ((safe m).mul e) ((safe k).mul f)⟩

end QIso.Hyperbolic

