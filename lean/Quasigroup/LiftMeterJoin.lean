import Quasigroup.LiftMeterPlan
import Quasigroup.VectorChainSkip

/-! The right route runs first on the way back. A successful combined return implies success at both stages. The exact answer stays equal to the uninstrumented route. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a m : ℕ}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open VectorChain
variable {A : Stage G} {H N : Subgroup G} {e i j : ℕ}
    {F : VectorChain.Frame A H e i} {R : VectorChain.Frame F.last N e j}

namespace Plan

def join (L : Plan F a) (K : Plan R b) : Plan (F.join R) (b+a) where
  solver := (L.solver,K.solver)
  active := K.active + L.active
  limit := Nat.add_le_add K.limit L.limit
  reverse s :=
    let y := K.reverse s
    let z := L.reverse y.answer
    ⟨z.answer,y.calls+z.calls,Nat.add_le_add y.upper z.upper,fun h => by
      have p : y.answer.val ≠ none := fun t => h (L.reject _ t).1
      exact congrArg₂ (· + ·) (y.full p) (z.full h)⟩
  same s := by
    change (L.reverse (K.reverse s).answer).answer =
      F.route.restore L.solver (R.route.restore K.solver s)
    rw [L.same,K.same]
  reject s h := by
    obtain ⟨p,q⟩ := K.reject s h
    obtain ⟨x,y⟩ := L.reject _ p
    exact ⟨x,(congrArg₂ (· + ·) q y).trans rfl⟩

def terminal (A : Stage G) (fix : A.board.Fixed N)
    (f : (A.board.X → ℕ) → G → Bool) (good : f = A.equal) :
    Plan (VectorChain.Frame.terminal (e := e) A fix f good) 0 where
  solver := PUnit.unit
  active := 0
  limit := le_rfl
  reverse s := ⟨s,0,le_rfl,fun _ => rfl⟩
  same _ := rfl
  reject _ h := ⟨h,rfl⟩

def skip (A : Stage G) (fix : A.board.Fixed N)
    (f : (A.board.X → ℕ) → G → Bool) (good : f = A.equal) :
    Plan (VectorChain.skip (e := e) A fix f good) b where
  solver := PUnit.unit
  active := 0
  limit := Nat.zero_le _
  reverse s := ⟨s,0,le_rfl,fun _ => rfl⟩
  same _ := rfl
  reject _ h := ⟨h,rfl⟩

end Plan

end QIso.LiftMeter

