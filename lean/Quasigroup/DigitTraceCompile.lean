import Quasigroup.DigitTraceStack

/-! The charged reverse traversal uses the very frames selected in the forward computation. Recounting uses the product of the actual quotient orders. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open LiftMeter CallCost
open VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {cost : ℕ → ℕ} (small : ∀ i, Small ⊤ (derived H i) (cost i))
variable (gen : groupOf S = ⊤)
variable {n : ℕ → ℕ}
    (quot : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))
set_option synthInstance.maxSize 8192

variable {z M : ℕ} (pol : Adic.Policy G z d M) (room : Nat.card G ≤ 2^z)


variable {l : Prices} (guide : PricedPolicy pol l)
set_option maxHeartbeats 3060000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 14500

def compileLog (A : Stage G) (limit : A.board.weight (P.card*d) ^ (9^R.length) ≤ M) :
    PlanLog (compilePlan cap v power ok small gen quot pol room A limit) l :=
  PlanLog.recount
    (stack cap v power ok small gen quot pol room guide R.length A (first v A) A.equal rfl limit)
    (LayerModuli.total cap quot R.length)

end QIso.DigitTrace

