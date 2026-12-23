import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Quasigroup.Congruence

/-! Positive powers of a two-sided ideal, indexed from zero.
The reverse order of multiplication under the involution is
handled by a separate induction on the right-generated powers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

def nextLevel (J : TwoSidedIdeal R) :=
  span {z | ∃ x ∈ J, ∃ y ∈ I, x*y = z}

def power : ℕ → TwoSidedIdeal R
  | 0 => I
  | n+1 => nextLevel I (power n)

theorem right (n : ℕ) {x y : R} (hx : x ∈ power I n) (hy : y ∈ I) :
    x*y ∈ power I (n+1) := subset_span ⟨x,hx,y,hy,rfl⟩

theorem down (n : ℕ) : power I (n+1) ≤ power I n := by
  apply span_le.mpr
  rintro _ ⟨x,hx,y,_,rfl⟩
  exact (power I n).mul_mem_right _ _ hx

theorem into (n : ℕ) : power I n ≤ I := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (down I n).trans ih

theorem left (n : ℕ) {x y : R} (hx : x ∈ I) (hy : y ∈ power I n) :
    x*y ∈ power I (n+1) := by
  induction n generalizing x y with
  | zero => exact right I 0 hx hy
  | succ n ih =>
    rw [power,nextLevel] at hy
    induction hy using span_induction generalizing x with
    | mem _ h =>
      obtain ⟨a,ha,b,hb,rfl⟩ := h
      rw [← mul_assoc]
      exact right I _ (ih hx ha) hb
    | zero => rw [mul_zero]; exact TwoSidedIdeal.zero_mem _
    | add _ _ _ _ ha hb => rw [mul_add]; exact add_mem _ (ha hx) (hb hx)
    | neg _ _ h => rw [mul_neg]; exact neg_mem _ (h hx)
    | left_absorb a _ _ h => rw [← mul_assoc]; exact h (I.mul_mem_right _ _ hx)
    | right_absorb a _ _ h => rw [← mul_assoc]; exact mul_mem_right _ _ _ (h hx)

theorem square (n : ℕ) {x y : R} (hx : x ∈ power I n) (hy : y ∈ power I n) :
    x*y ∈ power I (n+1) := right I n hx (into I n hy)

variable [StarRing R]
def Stable := ∀ x ∈ I, star x ∈ I

theorem stable (h : Stable I) (n : ℕ) : Stable (power I n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro z hz
    rw [power,nextLevel] at hz
    induction hz using span_induction with
    | mem _ m =>
      obtain ⟨a,ha,b,hb,rfl⟩ := m
      rw [star_mul]
      exact left I n (h b hb) (ih a ha)
    | zero => rw [star_zero]; exact TwoSidedIdeal.zero_mem _
    | add _ _ _ _ ha hb => rw [star_add]; exact add_mem _ ha hb
    | neg _ _ ha => rw [star_neg]; exact neg_mem _ ha
    | left_absorb _ _ _ ha => rw [star_mul]; exact mul_mem_right _ _ _ ha
    | right_absorb _ _ _ ha => rw [star_mul]; exact mul_mem_left _ _ _ ha

end QIso.Congruence.Filtration
