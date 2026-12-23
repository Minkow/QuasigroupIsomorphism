import Quasigroup.ConcentrateCenter
import Quasigroup.MiddleLarge

/-! For a single prime-field type the entropy factor is at most 1024 W. This uses the explicit lower bound W ≥ log₂(d+2) in the full table application. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}

structure Extent (X : Type u) [Fintype X] (p W d : ℕ) : Prop where
  nonzero : 1 ≤ d
  pos : 1 ≤ W
  prime : p ≤ 2^W
  log : d+2 ≤ 2^W
  order : Fintype.card X ≤ 2^d

namespace Extent
variable (h : Extent X p W d)
include h

theorem log_order : Real.logb 2 (Fintype.card X:ℝ) ≤ d := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos),Real.rpow_natCast]
  exact_mod_cast h.order

omit [AddCommGroup X] in
theorem factor : 512*((W:ℝ)+Real.logb 2 ((d:ℝ)+2)) ≤ 1024*(W:ℝ) := by
  have j : Real.logb 2 ((d:ℝ)+2) ≤ W := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity),Real.rpow_natCast]
    exact_mod_cast h.log
  linarith

variable [Fact p.Prime] [Module (ZMod p) X]

theorem bounds (n : S.Nonempty) {b : ℝ} (v : 0 ≤ b)
    (y : Energy.num (S-S) ≤ 2^b*Energy.num S) :
    |bits (center S) - Real.logb 2 (S.card:ℝ)| ≤ objective S (center S) ∧
      objective S (center S) ≤ 1024*W*b := by
  letI := nonempty_coe_sort.mpr n
  let f (x : S) := x.val
  have kill (x : X) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  obtain ⟨H,⟨u,h₁,_,h₂⟩,_⟩ := full_group f Subtype.val_injective kill W h.pos h.prime d
    (by exact_mod_cast h.nonzero) h.log_order
  have j : H = center S := by
    apply unique H n
    simp only [Greatest,Least,scores]
    exact u
  have t : doublingDeficit f ≤ b := by
    have z := Energy.deficit S (by positivity) y
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at z
    exact z
  have w : 0 ≤ 512*((W:ℝ)+Real.logb 2 ((d:ℝ)+2)) :=
    mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])))
  rw [← j,scores,← Fintype.card_coe]
  exact ⟨h₁,h₂.trans ((mul_le_mul_of_nonneg_left t w).trans
    (mul_le_mul_of_nonneg_right h.factor v))⟩

end Extent

end QIso.Concentration

