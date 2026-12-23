import Quasigroup.InterpolateLabels
import Quasigroup.InterpolateAugment

/-! Gate the enumeration before any extra values are tried. The gate is checked on spurious seeds as well. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]

def attempts (b : ℕ) (xs : List X) (s : List (X × Y)) :=
  let L := extra (input s) xs
  if L.length < bits (4*b) then labels Y L else ∅

theorem trial_bound (b : ℕ) (xs : List X) (s : List (X × Y)) :
    (attempts b xs s).card ≤ Fintype.card Y^(4*b).log2 := by
  unfold attempts
  dsimp only
  split
  · next h => exact (label_cost _).trans (Nat.pow_le_pow_right Fintype.card_pos
      (Nat.le_of_lt_succ h))
  exact Nat.zero_le _

def options (b : ℕ) (xs : List X) (s : List (X × Y)) :=
  (attempts b xs s).image fun u => decode (u ++ s)

theorem option_bound (b : ℕ) (xs : List X) (s : List (X × Y)) :
    (options b xs s).card ≤ Fintype.card Y^(4*b).log2 :=
  card_image_le.trans (trial_bound _ _ _)

variable {xs : List X} {s : List (X × Y)} {f : X →+ Y} {b : ℕ}

theorem recovers (full : ∀ x, x ∈ xs) (ok : matchesOn f s) :
    decode (tag f (extra (input s) xs) ++ s) = ⇑f := by
  have w : matchesOn f (tag f (extra (input s) xs) ++ s) := by
    intro p e
    rcases List.mem_append.mp e with h|h
    · exact agrees f _ _ h
    exact ok _ h
  funext x
  apply decode_correct w
  rw [input,List.map_append,← input,tagged]
  exact spans _ _ x (full x)

theorem complete (full : ∀ x, x ∈ xs) (ok : matchesOn f s)
    (large : Fintype.card X < 4*b*Nat.card (gen (input s))) :
    ⇑f ∈ options b xs s := by
  refine mem_image.mpr ⟨_,?_,recovers full ok⟩
  simp only [attempts,if_pos (finish large xs)]
  exact present _ _

end QIso.Interpolate

