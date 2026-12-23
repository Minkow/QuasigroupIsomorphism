import Quasigroup.SmallMoveClassRows
import Quasigroup.SmallMoveScan

/-! Compress one row per conjugacy class and compute its central quotient only on the winning row. The pool is built lazily, so small images never incur an array scan. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Tensor Numbering
variable [DecidableEq X]
variable [DecidableEq G] {l : ℕ}

open Moving Cut
variable {r m : ℕ} [Finite X] [Finite G]
    (gen : groupOf S = ⊤) (closed : stable W)
    (size : Nat.card X ≤ b) (base : Sims.Base (⊤ : Subgroup G) U)

def byClass (U : List X) (b : ℕ) (S : List G) (lazyW : Unit → List G) (r m : ℕ) :=
  let mem := Sims.member U b
  let score := fun T => number mem b T U
  if score S ≤ m then [] else
    let W := lazyW ()
    let L := (classes S W.length W).map (fun row => (Sims.memo U b row).selected)
    let T := pick score r L
    if m < centralSize mem W.length T then T else []

variable {lazyW : Unit → List G} (eq : lazyW () = W)
    (access : m < Nat.card G → ∃ N, Access N W r m)
include gen closed size base eq access

theorem by_class :
    let T := byClass U b S lazyW r m
    groupOf T = Cut.residual m (⊤ : Subgroup G) ∧ 2^T.length ≤ Nat.card G := by
  have score := order size base
  have yes := Sims.decides size base
  have tiny : groupOf ([] : List G) = (⊥ : Subgroup G) := empty
  have pos : 1 ≤ Nat.card G := Nat.card_pos
  simp only [byClass,eq,Sims.chosen,score S,gen,card_top]
  by_cases h : Nat.card G ≤ m
  · have e : Peel m (⊤ : Subgroup G) ⊥ := Peel.tiny (by rwa [card_top])
    simp [if_pos h,tiny,e.erases,pos]
  obtain ⟨N,d⟩ := access (lt_of_not_ge h)
  letI := d.normal
  let L := classRows (Sims.member U b) S W
  let T := pick (fun A => number (Sims.member U b) b A U) r L
  have winner : groupOf T = N ∧ (∀ x ∈ T, x ∈ W) ∧ 2^T.length ≤ Nat.card G :=
    best_row yes gen closed d.quasi d.hit score d.cap d.high
  have z := central_size yes closed winner.2.1
  rw [winner.1] at z
  rw [if_neg h]
  change groupOf (if m < centralSize (Sims.member U b) W.length T then T else []) = _ ∧
    2^(if m < centralSize (Sims.member U b) W.length T then T else []).length ≤ _
  rw [z]
  have t := Peel.normal_step d.normal d.small
  by_cases big : m < (center N).index
  · rw [if_pos big]
    exact ⟨winner.1.trans ((quasi_block d.quasi big).symm.trans t.same),winner.2.2⟩
  simp [if_neg big,tiny,(t.join (small_block (not_lt.mp big))).erases,pos]

end QIso.SmallMove

