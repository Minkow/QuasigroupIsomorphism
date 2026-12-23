import Quasigroup.PrimeCutsReaderCost

/-! Compress supplied local generators in the original vector action. The ambient group need not be enumerated. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
namespace Input
variable (D : Input G) [DecidableEq D.V]

def reduceKeys (points : List D.V) (S : List D.X) :=
  select (Sims.member points (D.p ^ points.length)) S

theorem reduce_eq (b : D.Basis) (S : List D.X) :
    groupOf (D.reduceKeys (D.vectors b) S) = groupOf S := by
  rw [reduceKeys,D.vector_length]
  exact Short.generates (Sims.decides D.size.le (D.base_of_basis b)) S

theorem reduce_size [Finite G] {q : ℕ} (b : D.Basis) (S : List D.X)
    (cap : Nat.card G ≤ 2^q) : (D.reduceKeys (D.vectors b) S).length ≤ q := by
  rw [reduceKeys,D.vector_length]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Short.short (Sims.decides D.size.le (D.base_of_basis b)) S).trans
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    ((Nat.card_le_card_of_surjective D.view D.onto).trans cap)

end Input

end QIso.PrimeCuts

