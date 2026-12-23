import Quasigroup.CutRowCost

/-! A cutoff as high as p^(l^2) suffices. No assumption says that a natural group of dimension at least l must survive the cutoff. -/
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

variable [Finite W] (f : G →* W) (r : Peel m ⊤ f.range)

theorem drop_cost (k : Peel m (⊤ : Subgroup W) ⊥) (pos : 0 < p)
    (matrix : Nat.card W ≤ p^(a^2)) (bound : Nat.card W ≤ p^(l^2+c*a)) :
    (drop f r k).fee ≤ p^((l+c)*a) := by
  rw [(drop f r k).lost rfl]
  exact discarded pos matrix bound

theorem pick_cost (Y : Subgroup W) (q : Quasi Y) (e : Peel m ⊤ Y)
    (pos : 0 < p) (matrix : Nat.card W ≤ p^(a^2)) (cut : m ≤ p^(l^2))
    (centered : Nat.card (center Y) * Y.index ≤ p^(c*a)) :
    (pick f r Y q e).fee ≤ p^((l+c)*a) := by
  unfold pick
  split
  · exact centered.trans (Nat.pow_le_pow_right pos (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  next h =>
    apply drop_cost _ _ _ pos matrix
    rw [←multiply Y,pow_add]
    exact Nat.mul_le_mul ((le_of_not_gt h).trans cut) centered

theorem six (Y : Subgroup W) (q : Quasi Y) (n : Y.Normal)
    (pos : 0 < p) (matrix : Nat.card W ≤ p^(a^2))
    (low : p^(5*a) ≤ m) (cut : m ≤ p^(l^2))
    (fee : Y.index ≤ p^(5*a)) (z : Nat.card (center Y) ≤ p^a) :
    (pick f r Y q (Peel.normal_step n (fee.trans low))).fee ≤ p^((l+6)*a) := by
  apply pick_cost _ _ _ _ _ pos matrix cut
  rw [show 6*a = a+5*a by omega,pow_add]
  exact Nat.mul_le_mul z fee

end Block

end QIso.Cut

