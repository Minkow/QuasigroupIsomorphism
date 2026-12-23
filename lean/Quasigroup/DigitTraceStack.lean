import Quasigroup.DigitTraceHop
import Quasigroup.LiftMeterChain

/-! Read the reverse traversal in its actual order. The same saved board and its quotient power bound feed the next comparison. -/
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
def stack (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H i))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal)
    (limit : A.board.weight (P.card*d) ^ (9^i) ≤ M) :
    PlanLog (schedule cap v power ok small gen quot pol room i A fix f eq limit) l := by
  induction i generalizing A with
  | zero =>
    unfold schedule
    simp only [walk,Finset.range_zero,Finset.sum_empty,eq_mpr_eq_cast,cast_eq]
    intro _
    exact Log.empty _
  | succ i ih =>
    let l := hop cap v power ok small gen quot i A fix f eq
    have step : l.last.board.weight (P.card*d) ^ (9^i) ≤ M := by
      have u := Nat.pow_le_pow_left l.route.size (9^i)
      rw [pow_one,←pow_mul,←pow_succ'] at u
      exact u.trans limit
    have p : A.board.degree ≤ M :=
      (show A.board.degree ≤ A.board.weight (P.card*d) by unfold Board.weight; omega).trans
        ((Nat.le_self_pow (by positivity : 9^(i+1) ≠ 0) _).trans limit)
    exact PlanLog.rename (Finset.sum_range_succ (fun j => LayerModuli.bill P d (n j)) i)
      (PlanLog.join (hopLog cap v power ok small gen quot pol room guide i A fix f eq p)
        (ih l.last l.route.fixed l.test l.good step))

end QIso.DigitTrace

