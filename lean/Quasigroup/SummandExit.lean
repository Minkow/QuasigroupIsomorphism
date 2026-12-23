import Quasigroup.SummandTargets

/-! The entire board is the ordered independent tuple. This removes an auxiliary union-rank test and its factor of r squared. -/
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
variable (xs : List X) (all : ∀ x, x ∈ xs)
variable [Fact p.Prime] [Module (ZMod p) X]
variable [Module (ZMod p) Y] {n : ℕ}
variable {J : Type w} (H : Finset J) (U : J → Finset Y)
  {η : ℝ}

theorem menu_price {i c : ℕ} (names : (i:ℝ) ≤ η*c)
    (letters : (n:ℝ) ≤ 2^(η*d)) :
    ((2^(d*i)*n^c:ℕ):ℝ) ≤ 2^(2*η*d*c) := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) letters c)
    (by positivity : 0 ≤ (2:ℝ)^(d*i))).trans ?_
  rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [Nat.cast_mul]
  linarith [mul_le_mul_of_nonneg_left names (Nat.cast_nonneg (α := ℝ) d)]

include all in
theorem exit_grid (old : H.card ≤ 2^(d*l)) (small : Fintype.card Y ≤ 2^d)
    (u : Limited A (sumsAt A K s) K m)
    (v : Fintype.card X ≤ 2*(plus (sumsAt A K (s+1)) (sums L)).card)
    (z : power A*num (plus (sumsAt A K s) (sums L))^3 < target p r X)
    (pos : 1 ≤ r) (room : ((r^2:ℕ):ℝ) ≤ η*d)
    (names : ((l+L.length+2*r:ℕ):ℝ) ≤ η*(r^2:ℕ))
    (letters : ((2^L.length*m:ℕ):ℝ) ≤ 2^(η*d)) :
    Thinning.Images p d η (Thinning.Related H A U) := by
  obtain ⟨w,t⟩ := board A (sumsAt A K s) K L xs all v z
  refine ⟨r^2,chosen A (sumsAt A K s) K L xs w,
    offers K H U p s L.length r (2^L.length*m),Nat.pow_pos pos,room,t.2,?_,
    fun _ h => offers_free _ _ _ h,?_⟩
  · exact (Nat.cast_le.mpr (offers_count K H U old small)).trans (menu_price names letters)
  exact offers_hit A K L xs H U u t

end QIso.Summands

