import Quasigroup.SimpleSize

/-! The quotient above the alternating power has at most one sign per coordinate and one permutation of the coordinates in the order estimate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.Maroti
open Equiv Subgroup Finset Diagonal
universe u v
variable {G : Type u} [Group G] [Finite G] {n r m : ℕ}

theorem signs (m : ℕ) : m.factorial ≤ 2*Nat.card (Alt m) := by
  by_cases h : 1 < m
  · haveI : Nontrivial (Fin m) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rwa [Fintype.card_fin])
    rw [Alt,two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_fin]
  · have p := Nat.card_pos (α := Alt m)
    have a : m.factorial ≤ 1 := Nat.factorial_le (show m ≤ 1 by omega)
    omega

theorem residual (r : ℕ) : 2^r * r.factorial ≤ 2^(r^2) := by
  have p : 2*r ≤ 2^r := by
    cases r with
    | zero => simp
    | succ r =>
      rw [pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      exact Nat.lt_two_pow_self
  refine (Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)).trans ?_
  rw [←mul_pow, sq r, pow_mul]
  exact Nat.pow_le_pow_left p _

omit [Finite G] in
theorem base_size (D : ProductAction G n) :
    Nat.card D.power.range = Nat.card (Alt D.m)^D.r := by
  rw [← Nat.card_congr (MonoidHom.ofInjective D.embed).toEquiv,Nat.card_fun,Nat.card_fin]

theorem index_size (D : ProductAction G n) : D.power.range.index ≤ 2^(D.r^2) := by
  have base := Nat.card_le_card_of_injective _ D.faithful
  rw [Nat.card_fun,Nat.card_perm,Nat.card_fin,Nat.card_fin] at base
  have top := D.topAction.range.card_le_card_group
  rw [Nat.card_perm,Nat.card_fin] at top
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := D.power.range))
  rw [card_mul_index,base_size D,← D.topAction.ker.card_mul_index,index_ker]
  calc
    _ ≤ (2*Nat.card (Alt D.m))^D.r * D.r.factorial :=
      Nat.mul_le_mul (base.trans (Nat.pow_le_pow_left (signs _) _)) top
    _ = Nat.card (Alt D.m)^D.r * (2^D.r * D.r.factorial) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (residual _)

end QIso.Factors.Maroti

