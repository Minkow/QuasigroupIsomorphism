import Quasigroup.VectorChainScheme
import Quasigroup.VectorChainPolicy

/-! Apply arbitrary certified terminal and lifting procedures, or run the fully specified fallback. Its index cost can be large. The answer concerns the original board before all reductions. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u v
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Subgroup Schreier NormalSection
variable {b : ℕ} {R : List (List G)} [H.Normal] (v : KernelScan.Valid H b R)
    (power : ∀ g ∈ H, g^common P d = 1)
variable [Finite G] {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {U : List Y} {m : ℕ} (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U)
    (gen : groupOf S = ⊤) (pos : 0 < m)
set_option synthInstance.maxSize 8192

namespace Frame
variable {e t r : ℕ} {A : Stage G} (F : Frame A H e t)
    (cap : Small ⊤ H r) (gen : groupOf S = ⊤)
    {member : G → List G → Bool} (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)

def direct : F.last.board.Answer :=
  F.last.via F.route.fixed cap gen ok F.test F.good

def solve : A.board.Answer := F.route.restore F.route.slow (F.direct cap gen ok)

def apply (s : F.route.need) (answer : F.last.board.Answer) : A.board.Answer :=
  F.route.restore s answer

end Frame

def answer (A : Stage G) : A.board.Answer :=
  (scheme v sz base gen pos A).solve (enough v sz base gen 0) gen (Sims.decides sz base)

def evaluate (A : Stage G) : State G := (answer v sz base gen pos A).val

theorem complete (A : Stage G) :
    (reply (evaluate v sz base gen pos A)).Correct A.board.Match :=
  (answer v sz base gen pos A).property

noncomputable def policy {z M : ℕ} (pol : Adic.Policy G z m M) (room : Nat.card G ≤ 2^z)
    (A : Stage G) (limit : A.board.weight ((spectrum U m R).card*m) ^ (9^R.length) ≤ M) :
    (scheme v sz base gen pos A).route.need :=
  usePolicy (legal sz base pos R) v (kills v sz base) (Sims.decides sz base)
    (enough v sz base gen) gen (sectionSize_eq v sz base) pol room A limit

end QIso.VectorChain

