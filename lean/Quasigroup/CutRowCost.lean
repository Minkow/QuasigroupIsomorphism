import Quasigroup.CutPrice

/-! For a discarded row take the smaller of the full matrix count and the cutoff estimate. This avoids a lower order formula for any of the classical groups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {p a l c : ℕ} (B : Block.{u,v} G m)
namespace Block

def fee := Nat.card (center B.R) * B.R.index

theorem all_fee [Finite W] (R : Subgroup W) (c : R = ⊥) :
    Nat.card (center R) * R.index = Nat.card W := by
  subst R
  have h : Nat.card (center (⊥ : Subgroup W)) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨inferInstance,inferInstance⟩
  rw [h,one_mul,index_bot]

theorem lost (c : B.R = ⊥) : B.fee = Nat.card B.P := all_fee _ c

theorem multiply [Finite W] (R : Subgroup W) :
    (center R).index * (Nat.card (center R) * R.index) = Nat.card W := by
  rw [←mul_assoc,index_mul_card,mul_comm,index_mul_card]

theorem discarded {v : ℕ} (pos : 0 < p) (matrix : v ≤ p^(a^2))
    (cut : v ≤ p^(l^2+c*a)) : v ≤ p^((l+c)*a) := by
  rcases le_total a l with h|h
  · exact matrix.trans (Nat.pow_le_pow_right pos (by
      rw [sq]
      exact Nat.mul_le_mul_right _ (h.trans (Nat.le_add_right _ _))))
  exact cut.trans (Nat.pow_le_pow_right pos (by
    rw [sq,add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _))

theorem price_bound (pos : 0 < p) (matrix : Nat.card B.P ≤ p^(a^2))
    (rule : B.fee ≤ p^(c*a) ∨ (B.R = ⊥ ∧ Nat.card B.P ≤ p^(l^2+c*a))) :
    B.fee ≤ p^((l+c)*a) := by
  rcases rule with small|⟨e,h⟩
  · exact small.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  rw [B.lost e]
  exact discarded pos matrix h

end Block

end QIso.Cut

