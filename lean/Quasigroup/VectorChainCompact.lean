import Quasigroup.VectorChainFrame
import Quasigroup.IndexBoardChoice

/-! Transport both directions and the solver type across an exact change of the final board. The weight and fixed subgroup guarantees are retained. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier
variable {e t i j : ℕ} {A : Stage G}

namespace Frame

def copy (F : Frame A N e t) (C : IndexBoard.Copy F.last N) : Frame A N e t where
  route := {
    last := C.B.board
    fixed := C.fixed
    size := (Nat.add_le_add_right (Nat.add_le_add_left C.size 1) e).trans F.route.size
    need := F.route.need
    slow := F.route.slow
    restore x s := F.route.restore x ⟨s.val,fun g => (C.agree g).symm.trans (s.property g)⟩
  }
  order := C.B.order
  test := C.test
  good := C.good
  forward g h := (C.agree g).mpr (F.forward g h)

variable [N.Normal] {m : ℕ} {T : List G}
    {member : G → List G → Bool} (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
    (gen : groupOf T = ⊤) (list : groupOf S = N) (small : Small ⊤ N m)

def compact (F : Frame A N e t) (depth : ℕ) :=
  F.copy (IndexBoard.choose ok gen list small F.last F.route.fixed F.test F.good depth)

theorem narrow (F : Frame A N e t) (depth : ℕ) (p : 0 < depth) (w : m < F.last.board.degree) :
    (F.compact ok gen list small depth).last.board.degree = N.index :=
  IndexBoard.saves ok gen list small F.last F.route.fixed F.test F.good depth p w

end Frame

end QIso.VectorChain

