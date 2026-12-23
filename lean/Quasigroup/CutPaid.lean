import Quasigroup.CutThreshold

/-! A retained row pays only for the primitive quotient and the center. This reserves the entire l*a term for a later restriction, including deletion of that row. -/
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

structure Paid (p l c a : ℕ) (B : Block.{u,v} G m) : Prop where
  matrix : Nat.card B.P ≤ p^(a^2)
  alternative : B.fee ≤ p^(c*a) ∨ (B.R = ⊥ ∧ Nat.card B.P ≤ p^(l^2+c*a))

theorem Paid.bound {B : Block.{u,v} G m} (b : Paid p l c a B) (pos : 0 < p) :
    B.fee ≤ p^((l+c)*a) := B.price_bound pos b.matrix b.alternative

theorem Paid.kept {B : Block.{u,v} G m} (b : Paid p l c a B) (z : B.R ≠ ⊥) :
    B.fee ≤ p^(c*a) := b.alternative.resolve_right (fun h => z h.1)

variable [Finite W] (f : G →* W) (r : Peel m ⊤ f.range)

theorem paid_drop (k : Peel m (⊤ : Subgroup W) ⊥)
    (matrix : Nat.card W ≤ p^(a^2)) (small : Nat.card W ≤ p^(l^2+c*a)) :
    Paid p l c a (drop f r k) := ⟨matrix,.inr ⟨rfl,small⟩⟩

theorem paid_pick (Y : Subgroup W) (q : Quasi Y) (e : Peel m ⊤ Y)
    (matrix : Nat.card W ≤ p^(a^2)) (cut : m ≤ p^(l^2))
    (centered : Nat.card (center Y) * Y.index ≤ p^(c*a)) :
    Paid p l c a (pick f r Y q e) := by
  unfold pick
  split
  · exact ⟨matrix,.inl centered⟩
  next h =>
    apply paid_drop _ _ _ matrix
    rw [←multiply Y,pow_add]
    exact Nat.mul_le_mul ((le_of_not_gt h).trans cut) centered

end Block

end QIso.Cut

