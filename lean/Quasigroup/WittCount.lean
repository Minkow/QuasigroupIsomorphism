import Quasigroup.WittSearch

/-! Even a full scan in every perpendicular complement uses fewer than two initial lists of ordered pairs in total. Count the list lengths and exclude all subsequent linear algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

variable {O : Model K X} {n : ℕ}
set_option maxHeartbeats 480000


variable [Finite X]

def volume (n : ℕ) {X : Type v} [AddCommGroup X] [Module K X] [Finite X]
    (O : Model K X) : ℕ :=
  match n with
  | 0 => 0
  | l + 1 => (pairs X).length +
    match first O with
    | none => 0
    | some P => volume l P.residual

theorem pairs_length (X : Type v) [Finite X] : (pairs X).length = Nat.card X ^ 2 := by
  letI := Fintype.ofFinite X
  rw [pairs,Finset.length_toList,Finset.card_univ,Fintype.card_prod,Nat.card_eq_fintype_card,
    pow_two]

theorem volume_bound [Finite K] (O : Model K X) : volume n O < 2 * Nat.card X ^ 2 := by
  induction n generalizing X with
  | zero =>
    rw [volume]
    have a : 0 < Nat.card X := Nat.card_pos
    positivity
  | succ l ih =>
    rw [volume,pairs_length]
    cases first O with
    | none =>
      have a : 0 < Nat.card X ^ 2 := pow_pos Nat.card_pos _
      simp only
      omega
    | some P =>
      have a : 2 * Nat.card P.part.rest ≤ Nat.card X := by
        rw [P.part.card]
        exact Nat.mul_le_mul_right _ Finite.one_lt_card
      have e := Nat.pow_le_pow_left a 2
      rw [mul_pow] at e
      have b := ih P.residual
      simp only
      omega

end QIso.Polar

