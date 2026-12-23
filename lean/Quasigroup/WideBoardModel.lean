import Quasigroup.WideBoardTransport
import Quasigroup.CarryEmbed

/-! An explicit tester for the joint group is inherited by restriction. A second independent permutation action supplies a base for sifting the visible group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000

open AxisLift
structure Model (G : Type u) [Group G] [Finite G] (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  cover : Cover G (space l).T
  size : bits cover.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n
  mass : xi cover.matrices.ker ≤ KnownBoard.allowance n c ε
  probe : G → Probe (Register l)
  test : ∀ g t, (g,t) ∈ cover.joint ↔ (probe g).test (evaluate l t)
  room : Carry.volume l ≤ 2*Real.logb 2 n

namespace Model
variable [Finite G] (p : Model G l n c ε)

def sub (H : Subgroup G) : Model H l n c ε where
  cover := p.cover.pull H.subtype
  size := (p.cover.bits_pull H.subtype H.subtype_injective).trans p.size
  mass := by
    let E := p.cover
    let π := H.subtype
    let f : (E.pull π).matrices.ker →* E.matrices.ker :=
      ((E.parent π).comp (E.pull π).matrices.ker.subtype).codRestrict _ (fun x => x.property)
    have i : Function.Injective f := fun _ _ e => Subtype.ext
      (E.parent_injective π H.subtype_injective (congrArg Subtype.val e))
    exact (xi_injective f i).trans p.mass
  probe g := p.probe g.val
  test g t := p.test g.val t
  room := p.room

include p in
theorem order (w : NameBoard.Ready n c ε) : Nat.card G ≤ 2^(6*costLog n*costLog n) := by
  rw [Nat.mul_assoc,← pow_two]
  exact (Nat.card_le_card_of_surjective p.cover.point p.cover.onto).trans
    (group_order p.cover w.core.big p.size)

end Model

end QIso.WideBoard

