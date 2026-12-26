import Supplement.Primitive.Faithful
import Supplement.Primitive.Short
import Supplement.Primitive.Budget
import Supplement.Primitive.Order

/-!
# The diagonal case without a generation hypothesis

For four or more factors the crude automorphism bound suffices.
For fewer factors, count the action on the point stabilizer instead.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}

theorem small_factorial (high : 25 ≤ n) (size : 15^r ≤ n^2) (small : r < 4) :
    lg r.factorial ≤ lg n / 2 := by
  have h : r.factorial^2 ≤ n := by
    by_cases v : r ≤ 2
    · exact (Nat.pow_le_pow_left (Nat.factorial_le v) 2).trans (by norm_num; omega)
    have e : r = 3 := by omega
    rw [e] at size ⊢
    norm_num [Nat.factorial] at size ⊢
    nlinarith
  have w := power_cost (Nat.factorial_pos _) h
  rw [Nat.cast_ofNat] at w
  linarith

theorem crude [Finite T] (J : Subgroup (MulAut T)) : bits J ≤ bits T * bits T := by
  have s := monotone Nat.card_pos (Soluble.aut_rough T J)
  rw [lg_pow] at s
  have t : (Nat.log 2 (Nat.card T) : ℝ) ≤ lg (Nat.card T) := by
    simpa only [lg,Nat.cast_ofNat] using Real.natLog_le_logb (Nat.card T) 2
  exact s.trans (mul_le_mul_of_nonneg_right t ((Nat.cast_nonneg _).trans t))

open MulAction Soluble
variable {X : Type u} [MulAction G X] {M : Subgroup G} [M.Normal] {q : M →* T} {x : X}
namespace Rows
variable (D : Rows q x) [IsSimpleGroup T] [Finite T] [Finite X] [Finite G]
  [Nontrivial X] [IsPretransitive G X] [IsPretransitive M X]

include D in
theorem diagonal_cost (faith : Function.Injective (conjugate M))
    (high : 25 ≤ Nat.card X) (k : Function.Injective (toPermHom G X)) (u : viewed q x = ⊤) :
    bits G ≤ budget (Nat.card X) := by
  have l := D.diagonal k u
  have h := fifteen D.na
  by_cases many : 4 ≤ D.r
  · obtain ⟨i,z⟩ := D.order faith
    have t : 3 ≤ bits T := by
      have e := floor_bits (by omega : 2^3 ≤ Nat.card T)
      rw [Nat.cast_ofNat] at e
      exact e
    have v := power_cost Nat.card_pos l
    rw [lg_pow,Nat.cast_ofNat] at v
    have b := mul_le_mul_of_nonneg_left (crude (D.act i).range) (Nat.cast_nonneg (α := ℝ) D.r)
    exact (count z).trans ((add_le_add_left b _).trans (pay_diagonal many t v))
  have p := small_factorial high ((Nat.pow_le_pow_left h _).trans l) (by omega)
  have y := economical_aut (D.full_nonabelian u) (D.point_size l)
  have z := monotone Nat.card_pos (D.point_order faith u)
  rw [lg_mul (Nat.mul_pos (Nat.factorial_pos _) Nat.card_pos) Nat.card_pos,
    lg_mul (Nat.factorial_pos _) Nat.card_pos] at z
  change lg (Nat.card G) ≤ _
  unfold bits at y
  unfold lg at z p y
  unfold budget lg
  linarith

end Rows

end QIso.Supplement.Primitive
