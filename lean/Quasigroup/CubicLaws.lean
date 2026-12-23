import Quasigroup.CubicProduct

/-! Three rows of signs or rotations. The same proof applies to
finite abelian groups of arbitrary prime-power exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

def PlaneOrder (A : Fin 3 × I → End M) (p : ℕ) : Prop :=
  (2 ≠ p ∧ ∀ i, A i*A i = 1) ∨ (3 ≠ p ∧ ∀ i, A i*A i*A i = 1)

variable [Fintype I] [Finite M] (prime : p.Prime) (order : Nat.card M = p^d)
    (small : Nat.card M ^ 2 < p^(Fintype.card I ^ 3))
    (comm : ∀ i j, Commute (A i) (A j)) (rows : Rows A)
include prime order small comm rows

theorem mixed_three (law : PlaneOrder A p) (a b : I) :
    tri (compareRows A a b) = 0 := by
  rcases law with ⟨away,sq⟩|⟨away,cube⟩
  · have h : Nat.Coprime 2 (Nat.card M) := by
      rw [order]
      exact ((Nat.coprime_primes Nat.prime_two prime).mpr away).pow_right _
    have le : Nat.card M ≤ Nat.card M ^ 2 := by rw [pow_two]; exact Nat.le_mul_self _
    exact cubic_zero (signs h sq comm) rows.odd prime order (le.trans_lt small)
      (fun _ => pure_two h (sq _) (sq _) (comm _ _))
  have card : Nat.card (M × M) = Nat.card M ^ 2 := by rw [Nat.card_prod,pow_two]
  have size : Nat.card (M × M) = p^(d*2) := by rw [card,order,pow_mul]
  have h : Nat.Coprime 3 (Nat.card (M × M)) := by
    rw [size]
    exact ((Nat.coprime_primes Nat.prime_three prime).mpr away).pow_right _
  have co (i j) := lift_comm (comm i j)
  have t (i) : dup (A i)*dup (A i)*dup (A i) = 1 := congrArg dup (cube i)
  have spec := (root M).spectrum h co t (fun i => diag_comm (A i))
  exact injective (cubic_zero (a := a) (b := b) spec rows.even prime size
    (card.trans_lt small) (fun _ => pure_three h (t _) (t _) (co _ _)))

end QIso.Planes
