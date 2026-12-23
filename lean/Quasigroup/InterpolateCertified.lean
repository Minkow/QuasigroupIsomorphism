import Quasigroup.InterpolateExponent

/-! What the operation count comprises. Each final cell, seed, additional value assignment and direct intercept trial counts once. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def records (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  if b = 0 then 0
  else if cheap b xs then Fintype.card Y * (attempts b xs ([] : List (X × Y))).card
  else
    let cells := if xs.length ≤ lengthCap (Fintype.card X) b then 0 else (testsets b xs).card
    cells + cost b xs R

theorem compact (b : ℕ) (xs : List X) (R : X → Finset Y) :
    (direct b xs R).card ≤ Fintype.card Y*(attempts b xs ([] : List (X × Y))).card := by
  refine (card_filter_le _ _).trans ?_
  exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans card_image_le)).trans_eq
    (by rw [card_univ])

theorem accounts (b : ℕ) (xs : List X) (R : X → Finset Y) :
    (solve b xs R).card ≤ records b xs R := by
  unfold solve records
  split
  · exact le_rfl
  split
  · exact compact _ _ _
  exact (charged b xs R).trans (Nat.le_add_left _ _)

def controlling (m n b w : ℕ) :=
  (m^2+1)^bits (4*b) + n^bits (4*b) + budget m n b w + 1

theorem log_estimate {w : ℕ} (fiber : ∀ x, (R x).card ≤ w) (b : ℕ) (xs : List X) :
    records b xs R + 1 ≤ controlling (Fintype.card X) (Fintype.card Y) b w := by
  unfold records controlling
  split
  · omega
  split
  · have u := Nat.mul_le_mul_left (Fintype.card Y) (trial_bound b xs ([] : List (X × Y)))
    rw [← pow_succ'] at u
    unfold bits
    omega
  have u := estimate fiber b xs
  have v := short_cover b xs
  dsimp only
  split <;> omega

theorem certified {w D L : ℕ} (s : Size (Fintype.card X) (Fintype.card Y) b w D L)
    (full : ∀ x, x ∈ xs) (fiber : ∀ x, (R x).card ≤ w) :
    (∀ f, f ∈ solve b xs R ↔ Aff f ∧ Fintype.card X ≤ b*(winning R f).card) ∧
    (solve b xs R).card ≤ records b xs R ∧ records b xs R + 1 ≤ 2^(28*D*L) := by
  refine ⟨solve_iff full,accounts _ _ _,?_⟩
  exact (log_estimate fiber b xs).trans s.envelope

end QIso.Interpolate

