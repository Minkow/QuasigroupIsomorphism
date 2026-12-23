import Quasigroup.SceneSelection
import Quasigroup.OrbitTheorem

/-! State the word-length test before constructing the points or
computing the actual deficit. The bound depends only on s,h,C. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Entropy.Window

theorem lg_mono {p q : ℕ} (hp : 0 < p) (le : p ≤ q) : lg p ≤ lg q :=
  Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast le))

theorem budget_mono {p q : ℕ} {K L : ℝ} (hp : 0 < p) (le : p ≤ q) (h : K ≤ L) :
    budget p K ≤ budget q L := by
  have c : countScale K ≤ countScale L := Nat.add_le_add_left (Nat.ceil_mono h) _
  exact Nat.mul_le_mul c (Nat.add_le_add (lg_mono hp le)
    (lg_mono (by unfold countScale; omega) (Nat.mul_le_mul_left 2 c)))

end QIso.Entropy.Window
namespace QIso.Geometry.FSize
open Entropy Window
variable {h C s t : ℕ}

def gapCap (h C : ℕ) : ℝ :=
  1 + ((b h C+4+3*a h*(b h C+a h):ℕ):ℝ) * Real.logb 2 (C:ℝ)

def wordCost (h C : ℕ) := budget (2*C^3) (gapCap h C)

theorem usable (ht : 74 ≤ t) (big : 1000000*t^3 ≤ s) : 2 ≤ words t s := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 10000000*t)).mpr
  have sq : 20 ≤ t^2 := le_trans (by decide : 20 ≤ 74^2) (Nat.pow_le_pow_left ht _)
  have := Nat.mul_le_mul_left t sq
  rw [show t^3 = t*t^2 by ring] at big
  omega

theorem ready (big : 1000000*(p h C)^3 ≤ s) :
    400*words (p h C) s + 10 ≤ joint (p h C) s ∧
      2 ≤ words (p h C) s ∧ 4*bridge h+4 ≤ joint (p h C) s := by
  obtain ⟨_,_,largep,ht⟩ := scale h C
  exact ⟨word_room (by omega) big,usable ht big,largep.trans (large (by omega) big).2.2⟩

end QIso.Geometry.FSize
