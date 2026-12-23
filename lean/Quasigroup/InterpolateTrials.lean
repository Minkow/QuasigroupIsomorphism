import Quasigroup.InterpolateExact

/-! Charge each seed once and every attempted completion separately, before images or unions identify equal functions. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def localCost (b : ℕ) (xs : List X) (E : Finset (X × Y)) :=
  ∑ a ∈ E, ∑ s ∈ seeds E a, ((attempts b xs s).card + 1)

def cost (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  let P := plan b xs
  ∑ a : X, localCost b xs (pairs R (shift a P))

theorem charge (b : ℕ) (xs : List X) (E : Finset (X × Y)) :
    (perShift b xs E).card ≤ localCost b xs E := by
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro a _
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro s _
  exact card_image_le.trans (card_image_le.trans (Nat.le_succ _))

theorem charged (b : ℕ) (xs : List X) (R : X → Finset Y) :
    (enumerate b xs R).card ≤ cost b xs R :=
  (card_filter_le _ _).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => charge _ _ _))

omit [Fintype X] [Fintype Y] [AddCommGroup X] [AddCommGroup Y] in
theorem pair_bound {w : ℕ} (h : ∀ x, (R x).card ≤ w) (P : List X) :
    (pairs R P).card ≤ P.length*w :=
  (card_biUnion_le_card_mul _ _ w fun x _ => card_image_le.trans (h x)).trans
    (Nat.mul_le_mul_right _ (List.toFinset_card_le P))

omit [Fintype Y] in
theorem seed_bound (E : Finset (X × Y)) (a : X × Y) :
    (seeds E a).card ≤ (E.card + 1)^(Fintype.card X).log2 :=
  (word_count _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right card_image_le _) _)

def factor (m n b r : ℕ) := r * ((r+1)^m.log2 * (n^(4*b).log2+1))

theorem local_bound {w : ℕ} {E : Finset (X × Y)} (h : E.card ≤ w) (b : ℕ) (xs : List X) :
    localCost b xs E ≤ factor (Fintype.card X) (Fintype.card Y) b w := by
  apply le_trans (b := E.card • ((w+1)^(Fintype.card X).log2 *
    (Fintype.card Y^(4*b).log2+1))) _ (Nat.mul_le_mul_right _ h)
  apply sum_le_card_nsmul
  intro a _
  refine (sum_le_card_nsmul _ _ _ (fun _ _ => Nat.add_le_add_right (trial_bound _ _ _) 1)).trans ?_
  exact Nat.mul_le_mul_right _ ((seed_bound _ _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right h _) _))

def budget (m n b w : ℕ) := m * factor m n b (lengthCap m b*w)

theorem estimate {w : ℕ} (h : ∀ x, (R x).card ≤ w) (b : ℕ) (xs : List X) :
    cost b xs R ≤ budget (Fintype.card X) (Fintype.card Y) b w := by
  unfold budget
  rw [← card_univ (α := X)]
  unfold cost
  dsimp only
  apply sum_le_card_nsmul
  intro a _
  rw [card_univ]
  apply local_bound
  refine (pair_bound h _).trans (Nat.mul_le_mul_right _ ?_)
  rw [shift,List.length_map]
  exact cap _ _

end QIso.Interpolate

