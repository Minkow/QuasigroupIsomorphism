import Quasigroup.SourcePlanRevision

/-! At a large marked set scan the one- and two-orbit extensions first. Only a negative scan starts the geometric test. The small case reads the first entry of the marked list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

def byChecks (b : Setup α n z s) (L : List (Page H))
    (r : (H.scope p.mark).Slow z)
    (ne : p.mark.Nonempty) (size : Real.logb 2 n / z ≤ Real.logb 2 p.mark.card) :
    Move n z (pos H (p::L)) := by
  have many := card_pos.mpr ne
  rw [← H.exact_count p.mark] at many size
  let G := data r
  cases examine (H.localMark p.mark) (tupleLength (density z)) (B z) (bound z)
      (z^12) G.root G.third ((by decide : 0 < 10).trans_le (lower b.ready.largeZ.pos))
      (fit b.ready.largeZ) with
  | good h => exact byBlocks b L (realize b r many size h)
  | failed F _ => exact move (Event.gap p L (dropOf b r F))

def byPairs (b : Setup α n z s) (L : List (Page H)) (ne : p.mark.Nonempty)
    (size : Real.logb 2 n / z ≤ Real.logb 2 p.mark.card) : Move n z (pos H (p::L)) := by
  let K := H.scope p.mark
  letI := fastDec K z
  cases scan (fast K z) (pairs K.Orbits) with
  | hit d _ h => exact move (Event.rapid p L {d.1,d.2} h)
  | miss h => exact byChecks b L (slow_of_scan h) ne size

def step (b : Setup α n z s) (L : List (Page H)) (r : Frame p)
    (h : (pos H (p::L)).Proper s) : Move n z (pos H (p::L)) := by
  letI : Decidable r.done := Nat.decLe _ _
  by_cases u : r.done
  · exact move (Event.pop p L (r.half.mp u))
  have ne := Config.Proper.waiting (H := H) (p := p) (L := L) h
    (lt_of_not_ge (mt r.half.mpr u))
  by_cases a : p.mark.card^z ≤ n
  · have nz : p.mark.toList ≠ [] := by
      intro e
      have r := card_pos.mpr ne
      rw [← length_toList,e] at r
      exact (Nat.lt_irrefl _ r)
    exact move (Event.single p L (p.mark.toList.head nz)
      (mem_toList.mp (List.head_mem nz)) ((thin b p).mp a))
  exact byPairs b L ne (le_of_not_ge (mt (thin b p).mpr a))

end QIso.SourcePlan

