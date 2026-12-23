import Quasigroup.ReindexKeys
import Quasigroup.DigitFactor

/-! A fiber bijection preserves both integer counts. The same code and color relation give identical decoded values, including the fallback. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}

variable {A : Type*} {B : Type*} [DecidableEq A] [DecidableEq B]
  (π : G → A) (σ : H → B)
  (v : ∀ x y, π x = π y ↔ σ (E x) = σ (E y))

theorem size (p : G → Prop) (r : H → Prop) [DecidablePred p] [DecidablePred r]
    (e : ∀ x, p x ↔ r (E x)) :
    (univ.filter p).card = (univ.filter r).card := by
  refine card_bij (fun x _ => E x) ?_ (fun _ _ _ _ h => E.injective h) ?_
  · exact fun x i => mem_filter.mpr ⟨mem_univ _,(e x).mp (mem_filter.mp i).2⟩
  intro y j
  obtain ⟨x,rfl⟩ := E.surjective y
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,(e x).mpr (mem_filter.mp j).2⟩,rfl⟩

include v in
theorem counts (u : G → Bool) (u' : H → Bool) (h : ∀ x, u x = u' (E x)) (x : G) :
    countAt π u (π x) = countAt σ u' (σ (E x)) := by
  have c := size E (fun y => π y = π x) (fun y => σ y = σ (E x)) (fun y => v y x)
  have d := size E (fun y => π y = π x ∧ u y) (fun y => σ y = σ (E x) ∧ u' y)
    (fun y => and_congr (v y x) (by rw [h]))
  simp only [countAt,filter_filter,c,d]

variable {C : Type w} {Y : Type t}
  (e : Y ↪ (C → Bool)) (f : G → Y) (g : H → Y)
  (eq : ∀ x, g (E x) = f x)
include v eq in
theorem dict (x : G) :
    dictionary e f π (π x) = dictionary e g σ (σ (E x)) := by
  have h := eq 0
  rw [map_zero] at h
  rw [dictionary,dictionary,h]
  congr 1
  funext c
  rw [← count_eq,← count_eq]
  exact counts E π σ v _ _ (fun t => by simp [digit,eq t]) x

end QIso.Fourier.Reindex

