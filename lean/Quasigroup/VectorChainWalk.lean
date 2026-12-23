import Quasigroup.VectorChainFactor
import Quasigroup.VectorChainSkip
import Quasigroup.VectorChainCompact

/-! A computable traversal of the list of lists. When no step remains the endpoint inherits the comparison routine of the most recent step, including the case of an empty chain. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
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

def hop (i : ℕ) (A : Stage G) (fix : A.board.Fixed (derived H (i+1)))
    (f : (A.board.X → ℕ) → G → Bool) (eq : f = A.equal) :
    Frame A (derived H i) (P.card*d) 1 :=
  if h : silent A (KernelScan.term R i) then
    skip A ((silent_iff A (v.groups i)).mp h) f eq
  else
    (one cap ok A (n i) (LayerModuli.lower cap _ (factor power i) (quot i))
      (v.groups i) fix (small i)).compact ok gen (v.groups i) (small i) i

def walk : (i : ℕ) → (A : Stage G) → A.board.Fixed (derived H i) →
    (f : (A.board.X → ℕ) → G → Bool) → f = A.equal → Frame A H (P.card*d) i
  | 0,A,fix,f,eq => Frame.terminal A fix f eq
  | i+1,A,fix,f,eq =>
    let l := hop cap v power ok small gen quot i A fix f eq
    l.join (walk i l.last l.route.fixed l.test l.good)

def compile (A : Stage G) : Frame A H (P.card*d) R.length :=
  walk cap v power ok small gen quot R.length A (first v A) A.equal rfl

end QIso.VectorChain

