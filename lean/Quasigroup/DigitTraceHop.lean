import Quasigroup.DigitTraceLayer
import Quasigroup.LiftMeterHop

/-! A silent row has no fee. The index board merely copies the surviving answer at a nonsilent row. -/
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
def hopLog (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H (i+1)))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal) (p : A.board.degree ≤ M) :
    PlanLog (hopPlan cap v power ok small gen quot pol room i A fix f eq p) l := by
  unfold hopPlan
  by_cases a : silent A (KernelScan.term R i) = true
  · have h : instDecidableEqBool (silent A (KernelScan.term R i)) true = isTrue a :=
      Subsingleton.elim _ _
    simp only [hop,h,eq_mpr_eq_cast,cast_eq]
    refine PlanLog.change ?_ _ ?_
    · exact dif_pos a
    intro _
    exact Log.empty _
  · have h : instDecidableEqBool (silent A (KernelScan.term R i)) true = isFalse a :=
      Subsingleton.elim _ _
    simp only [hop,h,eq_mpr_eq_cast,cast_eq]
    refine PlanLog.change ?_ _ ?_
    · exact dif_neg a
    let c := LayerModuli.lower cap _ (factor power i) (quot i)
    let L := one cap ok A (n i) c (v.groups i) fix (small i)
    let C := IndexBoard.choose ok gen (v.groups i) (small i)
      L.last L.route.fixed L.test L.good i
    exact PlanLog.copy (atLayer cap ok A (n i) c (v.groups i) fix (small i) pol room p guide) C

end QIso.DigitTrace

