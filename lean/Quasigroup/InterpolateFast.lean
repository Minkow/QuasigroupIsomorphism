import Quasigroup.InterpolateTrials

/-! If the original group already has few generators, use the same completion with no anchor or sample. This branch is certified by the actual scan. -/
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
variable {R : X → Finset Y} {b : ℕ} {xs : List X}

def direct (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  let V := options b xs ([] : List (X × Y))
  (univ.biUnion fun c => V.image fun f x => f x + c).filter fun f => check b R f

def cheap (b : ℕ) (xs : List X) := (extra [] xs).length < bits (4*b)

instance cheapDec (b : ℕ) (xs : List X) : Decidable (cheap b xs) :=
  inferInstanceAs (Decidable ((extra [] xs).length < bits (4*b)))

def solve (b : ℕ) (xs : List X) (R : X → Finset Y) :=
  if b = 0 then ∅ else if cheap b xs then direct b xs R else enumerate b xs R

theorem all_linear (full : ∀ x, x ∈ xs) (h : cheap b xs) (L : X →+ Y) :
    ⇑L ∈ options b xs ([] : List (X × Y)) := by
  have ok : matchesOn L [] := by simp [matchesOn]
  refine mem_image.mpr ⟨_,?_,recovers full ok⟩
  have e : (extra (input ([] : List (X × Y))) xs).length < bits (4*b) := h
  simp only [attempts,if_pos e]
  exact present _ _

theorem direct_iff (full : ∀ x, x ∈ xs) (h : cheap b xs) (f : X → Y) :
    f ∈ direct b xs R ↔ Aff f ∧ Enough b R f := by
  constructor
  · exact fun e => (check_iff _).mp (mem_filter.mp e).2
  intro p
  refine mem_filter.mpr ⟨?_,(check_iff _).mpr p⟩
  obtain ⟨L,c,eq⟩ := p.1
  exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨_,all_linear full h L,(funext eq).symm⟩⟩

theorem solve_iff (full : ∀ x, x ∈ xs) (f : X → Y) :
    f ∈ solve b xs R ↔ Aff f ∧ Fintype.card X ≤ b*(winning R f).card := by
  unfold solve
  split
  · next h => simp [h,Fintype.card_ne_zero]
  split
  · next h => exact direct_iff full h f
  exact exact_iff full f

theorem same (full : ∀ x, x ∈ xs) : solve b xs R = enumerate b xs R := by
  ext f
  rw [solve_iff full,exact_iff full]

theorem direct_bound (b : ℕ) (xs : List X) (R : X → Finset Y) :
    (direct b xs R).card ≤ Fintype.card Y^bits (4*b) := by
  rw [bits,pow_succ',direct]
  refine (card_filter_le _ _).trans ?_
  exact (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans (option_bound _ _ _))).trans_eq
    (by rw [card_univ])

end QIso.Interpolate

