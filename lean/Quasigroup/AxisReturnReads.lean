import Quasigroup.AxisReturnBases
import Quasigroup.AxisReturnCensus

/-! Replay the representative-list reads of the second restriction using exactly its local lists, its deck order and the generators from the first restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 5900000
set_option synthInstance.maxSize 24700
set_option synthInstance.maxHeartbeats 494000

variable (w : FibreScale.Ready n c ε)

open Carry KnownBoard FibreAction Short FlagScan
variable {G : Type u} [Group G] [Finite G] {l : List Axis.{u}}
    (u : Supply G l (FibreScale.enlarge n ε) c (FibreScale.tune ε))
    (law : Laws.{u} c)
    (A : FibreAction.Board G) (based : A.Based)
    (deg : A.degree ≤ FibreScale.enlarge n ε)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (order : Nat.card u.cover.joint ≤ 2^(tableZ n ε ^ 8 * costLog n ^ 2))

def reads : ℕ := by
  letI := A.action
  letI := KnownBoard.action u.cover A.X
  let J := KnownBoard.subgroup u.cover law
  let t := KnownBoard.tour u.cover law A.labels.entries (A.base based) u.keys u.generate
  let D := inside u.cover J
  let F : ∀ i, Deck (D i).V := fun _ => ResidualScan.allPoints _
  let O := ResidualScan.allPoints (ShearPlan.Keys (axes l))
  exact RootScan.reads D F t.keys t.all O.entries (KnownBoard.base l A.labels.entries)
    (2^(AxisScale.height n ε)) (costLog n) (tableZ n ε) 2 w.core.setup.localRoom
    law.classicalGroups.primitive ((inside_volume _ _).le.trans (tuples w.core.big room))

include order deg in
theorem reads_le : reads w u law A based room ≤ fuel n ε ^ 15 := by
  letI := A.action
  letI := action u.cover A.X
  let J := KnownBoard.subgroup u.cover law
  let t := KnownBoard.tour u.cover law A.labels.entries (A.base based) u.keys u.generate
  let D := inside u.cover J
  let F : ∀ i, Deck (D i).V := fun _ => ResidualScan.allPoints _
  let O := ResidualScan.allPoints (ShearPlan.Keys (axes l))
  have g := VectorChain.cutBase (KnownBoard.based u.cover A.labels.entries
    (A.base based)) J
  have h := (Nat.card_le_card_of_injective _ J.subtype_injective).trans order
  have cap := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (t.short.trans order)
  refine (census w.core.setup.localRoom law.classicalGroups.primitive D F t.keys t.all
    ((inside_volume _ _).le.trans (tuples w.core.big room)) O _ _ g (cards w A deg room) h).trans ?_
  refine read_envelope (two w) ?_ (mass w) (mass w) ((bases w A deg room).trans (width w))
    (width w) (cap.trans (mass w)) le_rfl
  exact (Nat.pow_le_pow_right (by decide) (le_trans (by omega) (tall w))).trans (width w)

end QIso.AxisReturn

