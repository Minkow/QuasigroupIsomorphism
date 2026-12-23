import Quasigroup.FlagScanEntry
import Quasigroup.SmallMoveScaled

/-! Rank and traversal caps for the fully computed flag at the existing table parameters. This counts arrays and caps, without a bit cost for a group operation. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000


open SmallMove PrimeCuts
variable [Finite G] {c L d z : ℕ}

theorem at_scale (r : Room c L d z) {S : List G} (gen : groupOf S = ⊤)
    (A : Deck V) (mass : Nat.card V ≤ 2^(L*d))
    (f : Function.Injective (SmallSlot.action G V)) (law : PrimitiveLaw.{u,u,u} p c) :
    let a := A.vectors.length
    let l := rankCut d z
    let R := compute p S gen A l
    let N := 2^(2*L*d^2/z)
    groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G ∧
    cap p a l ≤ N ∧ ∀ b ≤ a, p^(2*b*width b l) ≤ N := by
  rw [A.order p] at mass
  have small : A.vectors.length ≤ L*d :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans mass)
  obtain ⟨i,g⟩ := block_room r.twice small
  obtain ⟨a,b⟩ := compute_exact gen A f law i g
  exact ⟨a,b,cap_price r.first small mass,fun _ h => compact_arrays r.twice
    (h.trans small) ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos h).trans mass) r.cube⟩
end QIso.FlagScan

