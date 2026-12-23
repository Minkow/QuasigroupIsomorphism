import Quasigroup.DetectorQuotient

/-! Only the elementary quotient is charged. Surjective group maps cannot increase its cardinality. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector.Elementary
open Moving
universe u v w
variable {Q : Type u} [Group Q] {R : Type v} [Group R] {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 650000

theorem no_growth [Finite Q] (p : ℕ) [Fact p.Prime] (f : Q →* R) (sur : Function.Surjective f) :
    Nat.card (Quot p R) ≤ Nat.card (Quot p Q) := by
  letI : Finite (Quot p Q) := Finite.of_surjective _ (onto p Q)
  apply Nat.card_le_card_of_surjective (fun a => point p (f (pick a)))
  intro b
  obtain ⟨y,rfl⟩ := onto p R b
  obtain ⟨x,rfl⟩ := sur y
  refine ⟨point p x,Subtype.ext ?_⟩
  funext c
  exact read (fun z => c.val (f z))
    (by intro a b; dsimp only; rw [map_mul]; exact c.property _ _) (right (point p x))

variable {G : Type u} [Group G] {H P : Subgroup G} {s : G} [Finite P]

theorem cost (T : Marker p H P s) {m : ℕ} (cap : Nat.card (Quot p P) ≤ p^m) :
    Module.finrank (ZMod p) (space T).U ≤ m := by
  letI : Module.Finite (ZMod p) (space T).U := Module.Finite.of_finite
  have h : Nat.card (space T).U ≤ p^m := cap
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

end QIso.Detector.Elementary

