import Quasigroup.ConcentrateAccept

/-! For each accepted name the increase in log order due to taking differences is at most 22+10k. The comparison uses only the checked size condition. -/
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}
open Middle

open scoped Classical in
theorem doubling {C : Finset X} (v : A.Nonempty)
    (a : C = Energy.piece A (radius k) x) (b : 3*radius k*Energy.num A/4 ≤ Energy.num C) :
    Energy.num (C - C) ≤ 2^((22+10*k:ℕ):ℝ)*Energy.num C := by
  subst C
  have t := Energy.doubling A _ v (rpos _) b
  rw [show radius k^10 = (((2:ℝ)^(k+1))^10)⁻¹ by rw [radius_eq,inv_pow],
    ← div_eq_mul_inv,div_le_iff₀ (by positivity)] at t
  rw [Real.rpow_natCast,show 22+10*k = 12+(k+1)*10 by omega,pow_add,pow_mul]
  exact t.trans_eq (by ring)

omit [Fintype X] [AddCommGroup X] in
theorem cost (r : 1 ≤ W) (v : 1 ≤ k) :
    1024*(W:ℝ)*(↑(22+10*k:ℕ):ℝ)+↑(k+2:ℕ) ≤ penalty W k := by
  have a : 22*W ≤ 22*W*k := Nat.le_mul_of_pos_right _ v
  have b : k ≤ W*k := Nat.le_mul_of_pos_left _ r
  have f : 1024*W*(22+10*k)+(k+2) ≤ penalty W k := by
    unfold penalty
    rw [mul_add,show 1024*W*22 = 1024*(22*W) by ring,
      show 1024*W*(10*k) = 10240*(W*k) by ring,
      show 65536*W*k = 65536*(W*k) by ring]
    rw [mul_assoc] at a
    omega
  exact_mod_cast f

variable [DecidableEq X] (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)

include h u in
theorem distance (v : 1 ≤ k) :
    |bits (center (slice A k x)) - Real.logb 2 ((slice A k x).card:ℝ)| ≤
      objective (slice A k x) (center (slice A k x)) ∧
    objective (slice A k x) (center (slice A k x)) + ↑(k+2:ℕ) ≤ penalty W k := by
  obtain ⟨a,b⟩ := h.bounds (positive A u) (by positivity : (0:ℝ) ≤ ↑(22+10*k:ℕ))
    (doubling A ((accepted _).mp u).1 (slice_eq (k := k) A x) ((accepted _).mp u).2)
  exact ⟨a,(add_le_add b le_rfl).trans (cost h.pos v)⟩

end QIso.Concentration

