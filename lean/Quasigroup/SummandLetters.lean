import Quasigroup.SummandShifts

/-! Allow every first summand in a recorded representation after a binary shift. The target transports this set, even if the chosen source representative is not canonical. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {D : ℝ} {m : ℕ} {C E : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B E)

def options (x : X) :=
  (sums L).biUnion fun h =>
    if x-h ∈ rareSum A B K then first A B (x-h) else ∅

theorem mem_options {x y : X} :
    y ∈ options A B K L x ↔
      ∃ h ∈ sums L, x-h ∈ rareSum A B K ∧ y ∈ first A B (x-h) := by
  rw [options,mem_biUnion]
  apply exists_congr
  intro h
  by_cases v : x-h ∈ rareSum A B K <;> simp [v]

theorem exists_letter {x : X} (u : x ∈ plus (rareSum A B K) (sums L)) :
    (options A B K L x).Nonempty := by
  obtain ⟨y,v,h,c,rfl⟩ := (in_plus _).mp u
  obtain ⟨a,m⟩ := card_pos.mp ((in_rare _ _ _).mp v).1
  exact ⟨a,(mem_options _ _ _ _).mpr ⟨h,c,by simpa,by simpa⟩⟩

theorem remainder {x y : X} (u : y ∈ options A B K L x) :
    y ∈ A ∧ x-y ∈ plus B (sums L) := by
  obtain ⟨h,v,_,w⟩ := (mem_options _ _ _ _).mp u
  obtain ⟨m,n⟩ := (in_first _ _).mp w
  exact ⟨m,(in_plus _).mpr ⟨_,n,h,v,by abel⟩⟩

theorem option_count (x : X) (bound : ∀ w ∈ rareSum A B K, (first A B w).card ≤ m) :
    (options A B K L x).card ≤ 2^L.length*m := by
  refine (card_biUnion_le_card_mul _ _ m ?_).trans (Nat.mul_le_mul_right _ (count L))
  intro h _
  split
  next u => exact bound _ u
  simp

include a b in
theorem letters_move (x : X) {y : X} (u : y ∈ options A B K L x) :
    e y ∈ options C E K (L.map e) (e x) := by
  obtain ⟨h,v,w,z⟩ := (mem_options _ _ _ _).mp u
  refine (mem_options _ _ _ _).mpr ⟨e h,(sums_change L e _).mpr v,?_⟩
  rw [← map_sub]
  exact ⟨(rare_move K a b _).mpr w,(first_move a b _ _).mpr z⟩

end QIso.Summands

