import Quasigroup.VectorChainCompact

/-! Count prime-field calls in the backward pass. Each plan specifies a fixed number of available digits after idle layers are removed. A successful return visits every such digit. Rejection cannot create new calls below an empty answer. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a m : ℕ}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000

structure Trace (A : Board G) (n : ℕ) where
  answer : A.Answer
  calls : ℕ
  upper : calls ≤ n
  full : answer.val ≠ none → calls = n

open VectorChain
variable {A : Stage G} {N : Subgroup G} {e t : ℕ} {F : VectorChain.Frame A N e t}

structure Plan (F : VectorChain.Frame A N e t) (b : ℕ) where
  solver : F.route.need
  active : ℕ
  limit : active ≤ b
  reverse : F.last.board.Answer → Trace A.board active
  same : ∀ s, (reverse s).answer = F.route.restore solver s
  reject : ∀ s, s.val = none → (reverse s).answer.val = none ∧ (reverse s).calls = 0

namespace Plan

def recount (L : Plan F b) (bound : b ≤ n) : Plan F n where
  solver := L.solver
  active := L.active
  limit := L.limit.trans bound
  reverse := L.reverse
  same := L.same
  reject := L.reject

theorem budget (L : Plan F b) (s : F.last.board.Answer) :
    (L.reverse s).calls ≤ b := (L.reverse s).upper.trans L.limit

def copy (L : Plan F b) (C : IndexBoard.Copy F.last N) : Plan (F.copy C) b where
  solver := L.solver
  active := L.active
  limit := L.limit
  reverse s := L.reverse ⟨s.val,fun g => (C.agree g).symm.trans (s.property g)⟩
  same _ := L.same _
  reject _ h := L.reject _ h

end Plan

end QIso.LiftMeter

