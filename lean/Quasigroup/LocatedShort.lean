import Quasigroup.LocatedScan

/-! Each retained orbit pays for itself by doubling. This argument bounds the number of guesses before looking at any target images. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
variable (H : Stage P) (A : Finset H.Orbits)

theorem strict_size {l : List H.Orbits} (h : H.Strict l) :
    2^l.length * H.S.card ≤ (H.spanList l).card := by
  induction h with
  | nil => simp [spanList,H.empty]
  | @cons i l h g ih =>
    have b : H.spanList l ⊆ H.spanList (i::l) := by
      rw [spanList,spanList,List.toFinset_cons]
      exact H.expansion_le _ (subset_insert _ _)
    obtain ⟨x,hx,m⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨b,Ne.symm g⟩)
    have e := P.doubling _ _ (H.saturated _) (H.saturated _) b hx m
    rw [List.length_cons,pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans e

theorem strict_gain {l : List H.Orbits} (h : H.Strict l) :
    (l.length:ℝ) ≤ H.gain l.toFinset := by
  have b := logCount_mono (H.strict_size h)
  rw [logCount_mul (by positivity) H.positive,logCount_two] at b
  exact le_sub_iff_add_le.mpr b

def short := H.scan A.toList

theorem short_strict : H.Strict (H.short A) := (H.filtered _).1

theorem short_sub : (H.short A).toFinset ⊆ A := by
  intro i hi
  exact mem_toList.mp ((H.filtered A.toList).2.subset (List.mem_toFinset.mp hi))

theorem short_generates : H.spanned (H.short A).toFinset = H.spanned A :=
  (H.scan_span _).trans (by rw [spanList,toList_toFinset])

theorem short_gain : ((H.short A).length : ℝ) ≤ H.gain A := by
  have h := H.strict_gain (H.short_strict A)
  rwa [gain,H.short_generates] at h

theorem short_price (c : ℕ) :
    Real.logb 2 (((2^c)^(H.short A).length:ℕ):ℝ) ≤ H.gain A * c := by
  rw [logCount_pow,logCount_two]
  exact mul_le_mul_of_nonneg_right (H.short_gain _) (Nat.cast_nonneg _)

end Stage

end QIso.Geometry

