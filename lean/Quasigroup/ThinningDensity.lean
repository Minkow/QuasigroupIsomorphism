import Quasigroup.PaletteSchedule

/-! Normalize by the ambient order. The density of a translated intersection is exactly the autocorrelation of the zero-one indicator. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Fourier Fourier.Score Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p : ℕ}

def cut (h : X) := A.filter (fun x => x+h ∈ A)
def mark (x : X) : ℤ := if x ∈ A then 1 else 0
noncomputable def mass := num A / (Fintype.card X : ℝ)

omit [AddCommGroup X] [DecidableEq X] in
theorem mass_le : mass A ≤ 1 := by
  by_cases h : Fintype.card X = 0
  · simp [mass,h]
  have t : 0 < (Fintype.card X:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_univ A)) t.le

omit [AddCommGroup X] [DecidableEq X] in
theorem mass_nn : 0 ≤ mass A := by unfold mass num; positivity

omit [DecidableEq X] in
theorem mass_pos (v : A.Nonempty) : 0 < mass A :=
  div_pos (num_pos.mpr v) (Nat.cast_pos.mpr Fintype.card_pos)

omit [AddCommGroup X] in
theorem mark_mass : mean (fun x => (mark A x : ℝ)) = mass A := by
  have e : univ.filter (fun x => x ∈ A) = A := by ext x; simp
  simp only [mean,mark,Int.cast_ite,Int.cast_one,Int.cast_zero,
    ← sum_filter,e,sum_const,nsmul_eq_mul,mul_one,mass,num]

omit [AddCommGroup X] [Fintype X] in
theorem binary : Fourier.Small (complex (mark A)) := by
  intro x
  by_cases h : x ∈ A <;> simp [complex,mark,h]

omit [AddCommGroup X] in
theorem diagonal : Fourier.energy (complex (mark A)) = mass A := by
  rw [← mark_mass]
  apply mean_congr
  intro x
  by_cases h : x ∈ A <;> simp [complex,mark,h]

theorem overlap (h : X) : corr (complex (mark A)) h = (mass (cut A h) : ℂ) := by
  rw [← mark_mass,coe_mean]
  apply mean_congr
  intro x
  by_cases a : x ∈ A <;> by_cases b : x+h ∈ A <;> simp [diff,complex,mark,cut,a,b]

theorem moment2 : mean (fun h => mass (cut A h)^2) = fourth (complex (mark A)) := by
  rw [fourth_eq]
  apply mean_congr
  intro h
  rw [overlap,coe_norm (mass_nn _)]

omit [Fintype X] [Fintype Y] in
theorem cut_change (e : X ≃+ Y) (v : carries e.toEquiv A B) (h : X) :
    carries e.toEquiv (cut A h) (cut B (e h)) := by
  intro x
  simp only [cut,mem_filter]
  exact and_congr (v _) ((show e x+e h ∈ B ↔ x+h ∈ A by rw [← map_add]; exact v _))

end QIso.Thinning

