import Quasigroup.SmallMovePick

/-! A residual generator algorithm from two elementary procedures, membership and group order. In the high-order case a conjugation-invariant candidate list must meet one noncentral conjugacy class. Neither the quasisimple subgroup nor its action is given to the algorithm. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {S T W : List G} {b r k : ℕ}
    {member : G → List G → Bool} (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

open Moving Cut
variable [DecidableEq G] {m : ℕ} {score : List G → ℕ}

def recover (member : G → List G → Bool) (score : List G → ℕ) (S W : List G) (k r m : ℕ) :=
  if score S ≤ m then [] else
    let T := pick score r (candidates member S W k)
    if m < centralSize member W.length T then T else []

omit [DecidableEq G] in
theorem empty : groupOf ([] : List G) = ⊥ := by simp [groupOf]

structure Access (N : Subgroup G) (W : List G) (r m : ℕ) : Prop where
  normal : N.Normal
  quasi : Quasi N
  cap : Nat.card (center N)*N.index ≤ r
  high : r < Nat.card N
  small : N.index ≤ m
  hit : ∃ x : N, x.val ∈ W ∧ x ∉ center N

variable [Finite G] (gen : groupOf S = ⊤) (room : Nat.card G < 2^(k+1))
    (exactOrder : ∀ L, score L = Nat.card (groupOf L)) (closed : stable W)
    (access : m < Nat.card G → ∃ N, Access N W r m)

include ok gen room exactOrder closed access

theorem recover_exact :
    let T := recover member score S W k r m
    groupOf T = Cut.residual m (⊤ : Subgroup G) ∧ T.length ≤ k ∧ ∀ x ∈ T, x ∈ W := by
  have s : score S = Nat.card G := by rw [exactOrder,gen,card_top]
  unfold recover
  rw [s]
  dsimp only
  by_cases h : Nat.card G ≤ m
  · rw [if_pos h,empty]
    have e : Peel m (⊤ : Subgroup G) ⊥ := Peel.tiny (by rwa [card_top])
    simp [e.erases]
  rw [if_neg h]
  obtain ⟨N,d⟩ := access (lt_of_not_ge h)
  letI := d.normal
  have t := Peel.normal_step d.normal d.small
  let U := pick score r (candidates member S W k)
  have good : U ∈ candidates member S W k ∧ groupOf U = N :=
    pick_exact ok gen room exactOrder d.cap d.high d.quasi d.hit
  have eq := central_size ok closed (in_pool closed good.1)
  rw [good.2] at eq
  unfold U at eq
  rw [eq]
  by_cases big : m < (center N).index
  · rw [if_pos big]
    exact ⟨good.2.trans ((quasi_block d.quasi big).symm.trans t.same),
      candidates_short ok gen room good.1,in_pool closed good.1⟩
  rw [if_neg big,empty]
  simp [(t.join (small_block (not_lt.mp big))).erases]

end QIso.SmallMove

