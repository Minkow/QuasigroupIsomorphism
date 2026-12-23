import Supplement.Colors.Tuples
import Quasigroup.LatinTriple
import Quasigroup.NameBoardWindow

/-!
# Uniform capacity of the last color comparison

The same width works for a quasigroup and for the three tagged copies.
The point at which it suffices depends on the arity bound and the
exponent, independently of the number and values of the tables.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Colors
open Filter Latin PrimeCuts Clifford
variable {n k : ℕ} {ε : ℝ}

theorem eventually_width (k : ℕ) (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 3*(k+1) ≤ NameBoard.width n ε := by
  have g := ((tendsto_rpow_atTop pos).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [g.eventually (eventually_ge_atTop ((3*(k+1):ℕ):ℝ))] with n t
  have i : 3*(k+1) ≤ tableZ n ε := Nat.le_floor t
  unfold NameBoard.width NameBoard.cut
  omega

theorem capacity {A : Type} [Fintype A] (big : 2 ≤ n) (lo : 2 ≤ Nat.card A)
    (hi : Nat.card A ≤ 3*n) (room : 3*(k+1) ≤ NameBoard.width n ε) :
    Nat.card (Positions A k) ≤ NameBoard.limit n ε := by
  have j : 3*n ≤ n^3 := by
    rw [show 3 = 2+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_right _ ((by decide : 2+1 ≤ 2^2).trans (Nat.pow_le_pow_left big _))
  rw [card_positions]
  calc
    _ ≤ Nat.card A ^ (k+1) := sum_powers_le lo _
    _ ≤ (n^3)^(k+1) := Nat.pow_le_pow_left (hi.trans j) _
    _ ≤ (2^costLog n)^(3*(k+1)) := by rw [←pow_mul]; exact Nat.pow_le_pow_left (KnownBoard.binary big) _
    _ ≤ NameBoard.limit n ε := by
      rw [NameBoard.limit,←pow_mul,mul_comm (costLog n)]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ room)

theorem ordinary_capacity (big : 2 ≤ n) (room : 3*(k+1) ≤ NameBoard.width n ε) :
    Nat.card (Positions (Fin n) k) ≤ NameBoard.limit n ε :=
  capacity big (by rwa [Nat.card_fin]) (by rw [Nat.card_fin]; omega) room

theorem tagged_capacity (big : 2 ≤ n) (room : 3*(k+1) ≤ NameBoard.width n ε) :
    Nat.card (Positions (Point (Fin n)) k) ≤ NameBoard.limit n ε := by
  have size : Nat.card (Point (Fin n)) = 3*n := by
    rw [Point,Role,Nat.card_prod,Nat.card_fin,Nat.card_fin]
  exact capacity big (by omega) size.le room

end QIso.Supplement.Colors
