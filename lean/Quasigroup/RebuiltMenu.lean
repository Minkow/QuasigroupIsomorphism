import Quasigroup.RebuiltBatch
import Quasigroup.RebuiltNamed

/-! On admissible target portions run the new guide for every assignment of the short generating list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : Room n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
variable (V : View (pos H (p::L)) Q) (cert : PointCode.Record V.sheet l (Follow.price n (tableZ n ε)))

variable (A B : Finset H.Orbits) (U Y : Finset V.stage.Orbits) (m : ℕ) (a : Ink α)

def menu : List (Item (enlarged H (p::L) (A ∪ B)) Q l n c ε) :=
  if U.card ≤ 2^m ∧ Y.card ≤ 2^m then
    univ.toList.map fun t => named law w b room V cert (V.pairGuide A B U Y a t)
  else []

theorem menu_fits : List.Forall₂ Item.Fits
    (menu law w b room V cert A B U Y m a) (Tally.menu V A B U Y m a) := by
  rw [menu,Tally.menu]
  split
  · refine along univ.toList _ _ (fun i =>
      named_fits law w b room V cert (V.pairGuide A B U Y a i) ?_)
    change (List.finRange (H.short (A ∪ B)).length).length ≤ n
    rw [List.length_finRange]
    exact (Nat.lt_two_pow_self (n := (H.short (A ∪ B)).length)).le.trans (Tally.short b (A ∪ B))
  exact .nil

end QIso.Rebuilt

