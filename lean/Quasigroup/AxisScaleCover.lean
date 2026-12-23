import Quasigroup.AxisScaleCompile
import Quasigroup.KnownBoardBranch

/-! The action to be solved factors through the visible projection. The matrix action supplies the two restrictions on the joint group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Carry Short Schreier KnownBoard Clifford PrimeCuts
universe u
variable {G : Type u} [Group G] [Finite G] {l : List Axis.{u}}
    {c d z B m j p : ℕ} (D : Cover G (space l).T)
    (P : Parameters c d z 2 B) (large : 256*(PrimeCuts.allowance B z + 1)^3 < B*d^2)
    (win : AxisScale.Window d z B) (law : Laws.{u} c)
    (vol : Carry.orders l ≤ 2^(2*d)) (size : Nat.card D.joint ≤ 2^(B*d^2))
    {Y : Type u} [MulAction G Y] [Finite Y] (U : List Y)
    (front : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card (Domain Y l) ≤ 2^m)
    (room : 4*(2*d) ≤ m) (pos : 0 < m)
    {X : Type u} [Finite X] [Fact p.Prime] (σ : G →* Equiv.Perm X)
    (bound : Nat.card X ≤ 2^j) (hp : p ≤ 2^j) (fit : 2*d ≤ j) (jp : 0 < j) (width : z*m ≤ j)
set_option maxHeartbeats 6600000
set_option synthInstance.maxSize 24800
set_option synthInstance.maxHeartbeats 470000

def onCover (r : SmallMove.Room c 2 d z) (S : List D.joint) (gen : groupOf S = ⊤) :
    Paid (σ.comp D.point) p d (B*d^2) (losses z)
      ((subgroup D law).index*(2^(2*2*d^2/z)*2^(112*j))) (2^(22*j)) := by
  letI := action D Y
  let J := subgroup D law
  let t := tour D law U front S gen
  have reduced : Nat.card J ≤ 2^(B*d^2) :=
    (Nat.card_le_card_of_injective _ J.subtype_injective).trans size
  let a := compile (inside D J) P large win law.classicalGroups
    ((inside_volume D J).le.trans vol) reduced (base l U)
    (VectorChain.cutBase (based D U front) J) pts room pos
    ((σ.comp D.point).comp J.subtype) bound hp fit jp width r
    (inside_separate D J) (old D law) t.keys t.all
  exact lift (yes D U front) (test_iff D law U front S gen) le_rfl a

end QIso.AxisScale

