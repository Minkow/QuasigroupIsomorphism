import Quasigroup.MaskMeterGather

/-! Allow arbitrary cost counters in an atomic solver. The measured execution uses the same fuel, stops at the same failures and returns the identical list of generators. -/
set_option autoImplicit false
namespace QIso.MaskMeter
open Short Schreier Glue Soluble
universe u v w z r
variable {G : Type u} {X : Type v} {k : ℕ}
set_option maxHeartbeats 480000

variable [Group G] [MulAction G X] [DecidableEq X]
    (atom : Atomic G X) (call : G → List G → X → State G × ℕ)
    (eq : ∀ u S x, (call u S x).1 = atom u S x) (fee : ∀ u S x, (call u S x).2 ≤ k)
    (member : G → List G → Bool)

def singleton (u : G) (S : List G) : List X → Outcome G
  | [] => idle (some (u,S))
  | x::_ =>
    let t := call u S x
    ⟨t.1,1,t.2⟩

def walk : ℕ → Routine G X
  | 0 => fun u S _ => idle (shrink member (some (u,S)))
  | i+1 => economical member (fun u S U =>
    if 1 < U.toFinset.card then Soluble.divide (walk i) u (plan S U)
    else singleton call u S U)

def run : Routine G X := fun u S U => walk call member U.toFinset.card u S U

include eq fee
omit [MulAction G X] [DecidableEq X] [Group G] in
theorem single : Follows k (singleton call) (simple atom) := by
  intro u S U
  cases U with
  | nil => exact empty _
  | cons x L => exact ⟨eq u S x,rfl,(fee u S x).trans_eq (Nat.mul_one _).symm⟩

theorem follow (i : ℕ) : Follows k (walk call member i) (recurse atom member i) := by
  induction i with
  | zero => rw [walk,recurse]; exact fun _ _ _ => empty _
  | succ i ih =>
    rw [walk,recurse]
    apply trim
    intro u S U
    dsimp only [Soluble.step]
    by_cases e : 1 < U.toFinset.card
    · rw [if_pos e,if_pos e]
      exact split ih _ _
    · rw [if_neg e,if_neg e]
      exact single atom call eq fee u S U

theorem comparable : Follows k (run call member) (execute atom member) :=
  fun u S U => follow atom call eq fee member U.toFinset.card u S U

end QIso.MaskMeter

