import Quasigroup.LayerData

/-! A forward reduction supplies a reverse map on complete answers.
The potential bounds positions on every subsequent board. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

def weight (b : Board G) (e : ℕ) := 1 + b.degree + e

namespace Pass
variable (p : Pass b N e)

theorem next_size : p.next.weight e ≤ b.weight e ^ 9 := by
  let W := b.weight e
  have pos : 1 ≤ W := by unfold W weight; omega
  have small : b.degree ≤ W := by unfold W weight; omega
  have a : W ≤ W^8 := by
    have j := Nat.pow_le_pow_right pos (show 1 ≤ 8 by decide)
    rwa [pow_one] at j
  have u : 1 + b.degree + e ≤ W^8 * (1+b.degree) :=
    a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have t := Nat.mul_le_mul_right e (Nat.pow_le_pow_left small 8)
  change 1 + p.next.degree + e ≤ W^9
  calc
    _ ≤ W^8 * (1 + b.degree) + W^8 * e := by have h := p.size; omega
    _ = W^9 := by rw [←Nat.mul_add,pow_succ]; rfl

end Pass

structure Route (b : Board G) (N : Subgroup G) (e t : ℕ) where
  last : Board G
  fixed : last.Fixed N
  size : last.weight e ≤ b.weight e ^ (9^t)
  need : Type u
  slow : need
  restore : need → last.Answer → b.Answer

namespace Route

def done (f : b.Fixed N) : Route b N e 0 where
  last := b
  fixed := f
  size := by simp
  need := PUnit
  slow := PUnit.unit
  restore _ t := t

def prepend {t : ℕ} (p : Pass b H e) (tail : Route p.next N e t) : Route b N e (t+1) where
  last := tail.last
  fixed := tail.fixed
  size := calc
    _ ≤ p.next.weight e ^ (9^t) := tail.size
    _ ≤ (b.weight e ^ 9) ^ (9^t) := Nat.pow_le_pow_left p.next_size _
    _ = _ := by rw [←pow_mul,pow_succ' 9 t]
  need := p.need × tail.need
  slow := (p.slow,tail.slow)
  restore v z := p.restore v.1 (tail.restore v.2 z)

end Route

end Board
end QIso.Shifts
