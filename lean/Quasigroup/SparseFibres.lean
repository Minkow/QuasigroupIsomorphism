import Quasigroup.SparseAlternative

/-! Dichotomy for the last-coordinate fibers. The exact loss is linear in the original density, including all oversized fibers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [Fintype A] {B : Type v} [Fintype B] {C : Type w} [Fintype C]
  (R : A → Finset B)

variable (L : ℝ)

def raw (z : A × B) := z.2 ∈ R z.1
def large (x : A) := L < num (R x)
def trimmed (x : A) := if large R L x then ∅ else R x
def Dichotomy := ∀ x, num (R x) ≤ L ∨ (Fintype.card B:ℝ) ≤ L * num (R x)

omit [Fintype A] [Fintype B] in
theorem trimmed_thin (p : 0 ≤ L) : thin (trimmed R L) L := by
  intro x
  rw [trimmed]
  split
  · simpa only [num,card_empty,Nat.cast_zero] using p
  next h => exact le_of_not_gt h

theorem disintegrate : density (raw R) =
    mean (fun x => num (R x)/(Fintype.card B:ℝ)) := by
  unfold density
  rw [mean_prod]
  refine mean_congr fun x => ?_
  change density (fun y => y ∈ R x) = _
  rw [density_card,num]
  congr 3
  ext; simp

theorem oversized [Nonempty B] (p : 0 ≤ L) (h : Dichotomy R L) :
    density (large R L) ≤ L * density (raw R) := by
  have t : 0 < (Fintype.card B:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [disintegrate,← mean_left]
  apply mean_le
  intro x
  split
  next a =>
    rw [← mul_div_assoc,le_div_iff₀ t,one_mul]
    exact (h x).resolve_left (not_le.mpr a)
  exact mul_nonneg p (div_nonneg (num_zero _) t.le)

theorem either_bound {P Q E : A → Prop} (v : ∀ x, E x → P x ∨ Q x) :
    density E ≤ density P + density Q := by
  unfold density
  rw [← mean_add]
  apply mean_le
  intro x
  by_cases t : E x
  · rcases v x t with a|b
    · rw [if_pos t,if_pos a]; exact le_add_of_nonneg_right (pos _)
    rw [if_pos t,if_pos b]; exact le_add_of_nonneg_left (pos _)
  rw [if_neg t]
  exact add_nonneg (pos _) (pos _)

end QIso.Sparse

