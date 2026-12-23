import Quasigroup.ExplicitPositionBudget

/-! The coordinate queries add to the number of visited flags. Their cost is paid once for the full matrix coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ExplicitPosition
open Carry Wiring Wiring.Copies Short Schreier Glue
universe u v w z t r l
variable {I : Type v} {A : I → Axis.{u}} {C : Type w} [Group C]
    {X : Type z} [MulAction C X] {Z : Type t} {d a : ℕ}
attribute [local instance] DiagonalAction.onPoints DiagonalAction.enumeration
open FlagRun
variable [Fintype I]
namespace Model
variable (M : Model C X A a) (r : C) (S : List C) (c e : X → Z)
    (T : ∀ i, MatrixMeet.Solver (A i)) (P : M.Search r S c e d) (D : P.Data)

theorem count_bound (b : Budget A a d) :
    M.calls r S c e T P D ≤ 2^(11*d) := by
  have q : Fintype.card I ≤ size d := Nat.cast_le.mp (b.count.trans (Nat.le_ceil _))
  have g : size d ≤ d := (Nat.le_self_pow (by decide : 10 ≠ 0) _).trans b.room.large
  have l : Fintype.card I ≤ 2^d := q.trans (g.trans Nat.lt_two_pow_self.le)
  refine (M.calls_bound r S c e T P D).trans ?_
  calc
    _ ≤ ∑ _i : I, (2^d)^10 := Finset.sum_le_sum fun i _ =>
      Nat.pow_le_pow_left ((MatrixMeet.slot_size A i).trans b.total) _
    _ = Fintype.card I * (2^d)^10 := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    _ ≤ 2^d * (2^d)^10 := Nat.mul_le_mul_right _ l
    _ = _ := by rw [←pow_mul,←pow_add,show d+d*10 = 11*d by omega]

theorem combined (b : Budget A a d) :
    ((M.nodes r S c e P D + M.calls r S c e T P D : ℕ):ℝ) ≤
      2^(24*(d:ℝ)^((2:ℝ)-σ)) := by
  have y : (1:ℝ) ≤ d := by
    exact_mod_cast (Nat.one_le_pow 10 _ b.room.pos).trans b.room.large
  have v : (d:ℝ) ≤ (d:ℝ)^((2:ℝ)-σ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le y (show 1 ≤ (2:ℝ)-σ by norm_num [σ])
  have h : (M.calls r S c e T P D:ℝ) ≤ 2^(23*(d:ℝ)^((2:ℝ)-σ)) := by
    refine (Nat.cast_le.mpr (M.count_bound r S c e T P D b)).trans ?_
    rw [Nat.cast_pow,← Real.rpow_natCast]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Nat.cast_add]
  apply (add_le_add (M.nodes_bound r S c e P D b) h).trans
  rw [←mul_two,←Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Model

end QIso.ExplicitPosition

