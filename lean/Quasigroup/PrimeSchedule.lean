import Quasigroup.PrimePass
import Quasigroup.TranslationSeries

/-! Bound the size of every intermediate board, and supply the
complete reverse pass for a series of primary moduli. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.Board.Series
open Adic Short
universe u
variable {G : Type u} [Group G] {H N L : Subgroup G}
  {a d M e c t : ℕ}

def Schedule (d c : ℕ) {H N : Subgroup G} {t : ℕ} : Series e H N t → Type
  | .stop => Unit
  | .step x s => {_plan : PrimePowers x.m d // Fintype.card x.K ≤ c} × Schedule d c s

def slots {H N : Subgroup G} {t : ℕ} :
    (s : Series e H N t) → Schedule d c s → ℕ
  | .stop, _ => 0
  | .step _ s, r => (∑ k, r.1.val.e k) + slots s r.2

theorem slot_bound (s : Series e H N t) (r : Schedule d c s) :
    slots s r ≤ t*(c*Nat.log 2 d) := by
  induction s with
  | stop => simp [slots]
  | @step H N L t x s ih =>
    rw [slots,Nat.succ_mul,add_comm (t*_)]
    exact Nat.add_le_add (r.1.val.sum.trans (Nat.mul_le_mul_right _ r.1.property)) (ih r.2)

theorem prefix_bound {b : Board G} (p : Pass b N e)
    (limit : b.weight e ^ (9^(t+1)) ≤ M) : p.next.weight e ^ (9^t) ≤ M :=
  (Nat.pow_le_pow_left p.next_size _).trans (by
    rw [←pow_mul,←pow_succ' 9 t]; exact limit)

theorem degree_bound {b : Board G} (limit : b.weight e ^ (9^t) ≤ M) : b.degree ≤ M := by
  have h : 1 ≤ b.weight e := by unfold weight; omega
  have p := Nat.pow_le_pow_right h (show 1 ≤ 9^t from Nat.one_le_pow _ _ (by decide))
  rw [pow_one] at p
  exact (show b.degree ≤ b.weight e by unfold weight; omega).trans (p.trans limit)

variable [Finite G] {member : G → List G → Bool}
    (pol : Policy G a d M) (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (room : Nat.card G ≤ 2^a)

def supply {H N : Subgroup G} {t : ℕ} :
    (s : Series e H N t) → Schedule d c s → (b : Board G) → (fix : b.Fixed H) →
    b.weight e ^ (9^t) ≤ M → (s.route member ok b fix).need
  | .stop, _, _, _, _ => PUnit.unit
  | .step x s, r, b, fix, limit =>
    let p := x.eliminate member ok b fix
    (x.supply pol ok r.1.val room b fix (degree_bound limit),
      supply s r.2 p.next p.fixed (prefix_bound p limit))

end QIso.Shifts.Board.Series
