import Quasigroup.ClusterDetection
import Quasigroup.ClusterTight

/-! One scan over translated coefficient arrays yields either a slot violating the small-set bound or a small intrinsic partition of the qualifying slopes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {p : ℕ} [Fact p.Prime] {J : Type t} [Fintype J]
  {V : J → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module (ZMod p) (V j)]
  [∀ j, Fintype (V j)] (π : ∀ j, Y →+ V j)
variable [Module (ZMod p) Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {T W d b : ℕ} {xs : List X} {A : X → Finset Y}
open Paper

theorem alternative (h : Range T (Paper.rows d) (densityBits d) d) (w : W ≤ T)
    (slots : Fintype.card J ≤ T) (base : p ≤ 2^T)
    (rate : b ≤ 2^densityBits d) (fiber : ∀ z, (A z).card ≤ b) (full : ∀ x, x ∈ xs)
    (sep : separates π) :
    Tight (Interpolate.slopes b xs A) p (width T) (p^radius d) ∨
    ∃ (x : Fin (Paper.rows d) → X) (a : Fin (width T) → X) (j : J),
      ((observed A p x a).image (π j)).card ^ T < 2^d ∧
      slotCap T W (Paper.rows d) < Module.finrank (ZMod p) (slot π p (observed A p x a) j) := by
  by_cases pack : Excluded p (Interpolate.slopes b xs A) (width T) (p^radius d)
  · exact Or.inl (compress (Nat.pow_pos (Fact.out : p.Prime).pos) pack)
  exact Or.inr (find_slot π h w slots base rate fiber full sep pack)

omit [Module (ZMod p) Y] [DecidableEq X] [DecidableEq Y] [Fintype Y]
  [AddCommGroup X] [Fact (Nat.Prime p)] in
theorem scans (h : Range T (Paper.rows d) (densityBits d) d)
    (m : Fintype.card X ≤ 2^(d*T)) (base : p ≤ 2^T) (rate : b ≤ 2^densityBits d) :
    ((Fintype.card X^(Paper.rows d+width T) * (width T * p^Paper.rows d * b) : ℕ) : ℝ)
      ≤ 2^((d:ℝ)^(1.5:ℝ)) := by
  have a := Nat.cast_le (α := ℝ) |>.mpr (h.scan m base rate)
  apply a.trans
  have e := h.long_enough
  have v : 0 < d := (Nat.pow_pos (by omega : 0 < Paper.rows d)).trans_le h.top
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  refine (mul_le_mul_of_nonneg_left (fourth v) (Nat.cast_nonneg d)).trans_eq ?_
  rw [show (1.5:ℝ) = 1+0.5 by norm_num, Real.rpow_add (Nat.cast_pos.mpr v), Real.rpow_one]

end QIso.Cluster

