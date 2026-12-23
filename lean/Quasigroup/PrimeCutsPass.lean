import Quasigroup.PrimeCutsMemo
import Quasigroup.SiftAggregate
import Quasigroup.OrbitActual

/-! Track the two ambient filters and all membership queries. The bound uses the actual subgroup index r. The stopping parameter n may be larger by an arbitrary amount. -/
set_option autoImplicit false
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Short Schreier
open Subgroup
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] (V : List Y) (m : ℕ) (A : List G)
    {q n r w : ℕ}

def passReads (test : G → Bool) (price : G → ℕ) (n : ℕ) :=
  let T := (Sims.memo V m A).selected
  let R := tour test T n
  Sims.memoCost V m A + fullReads test price T n +
    Sims.memoCost V m (raw test T R)

def passBound (v m q len r w : ℕ) :=
  Sims.allowance v (v*m) q len + (r+1)*(2*q*r*r)*w +
    Sims.allowance v (v*m) q (2*q*r)

variable [Finite G] [Finite Y] (base : Sims.Base (⊤ : Subgroup G) V)
  (degree : Nat.card Y ≤ m) (gen : groupOf A = ⊤) (size : Nat.card G ≤ 2^q)
  {H : Subgroup G} {test : G → Bool} {price : G → ℕ}
  (hit : ∀ x, test x = true ↔ x ∈ H) (cost : ∀ x, price x ≤ w)
  (idx : H.index ≤ r) (cap : r ≤ n)

include base degree gen size hit cost idx cap

theorem pass_bound :
    passReads V m A test price n ≤ passBound V.length m q A.length r w := by
  let T := (Sims.memo V m A).selected
  have e : groupOf T = ⊤ := by
    rw [show T = _ from Sims.chosen V m A,Short.generates (Sims.decides degree base),gen]
  have l : T.length ≤ q := Sims.memo_short degree base size _
  have u : (tour test T r).length ≤ r := by
    let p := traverse e hit (Sims.decides degree base) idx
    exact (reps_eq e hit (Sims.decides degree base) idx) ▸ p.few
  have small : (tour test T n).length ≤ r := by rw [extend_tour u cap]; exact u
  have bound : (raw test T (tour test T n)).length ≤ 2*q*r := by
    rw [raw_count]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ l) small
  refine Nat.add_le_add (Nat.add_le_add (Sims.charge _ _ _ l) ?_)
    ((Sims.charge _ _ _ (Sims.memo_short degree base size _)).trans (Sims.allowance_len bound))
  exact (actual_reads cost small).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ l)))))

end QIso.PrimeCuts

