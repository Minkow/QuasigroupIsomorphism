import Quasigroup.SourcePlanMove
import Quasigroup.WindowRunExit

/-! A local realization only has to run with the neutral provisional predicate. Its estimates and compatibility with every target follow separately. Only the earlier geometric completion is supplied as a witness here. The frame, word equality routine and minimizing table are constructed in WindowRun. -/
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

open Geometry.Probe

def fromLayout (b : Setup α n z s) (r : (H.scope p.mark).Slow z)
    (big : Real.logb 2 n / z ≤ Real.logb 2 (H.localMark p.mark).card)
    (U : (data r).Output (H.localMark p.mark) Synthetic.veblenYoung)
    (run : U.U.other = neutral (H.localMark p.mark) (B z) (bound z)) :
    Chart p n z := by
  refine ⟨r,U,(U.matrix_charge b.ready big).1,(U.matrix_charge b.ready big).2,
    U.prime_length b.ready.largeZ,?_⟩
  intro γ _ R Y f
  let K := f.induced r (A := H.localMark p.mark) rfl
  have size : Fintype.card γ ≤ n :=
    (Fintype.card_congr K.e).symm.trans_le ((H.local_card p.mark).trans b.ambient)
  obtain ⟨Z,m⟩ := K.equivariant U run
    ((by decide : 2 ≤ 10).trans (lower b.ready.largeZ.pos))
    b.ready.largeZ.size b.ready.largeZ.enough
  exact ⟨ZScale.pool_bound (G := f.target r) _ b.ready size,Z,m,Z.included⟩

def realize (b : Setup α n z s) (r : (H.scope p.mark).Slow z)
    (many : 0 < (H.localMark p.mark).card)
    (big : Real.logb 2 n / z ≤ Real.logb 2 (H.localMark p.mark).card)
    (h : (data r).accepts (H.localMark p.mark)) : Chart p n z := by
  let e := WindowRun.prepare Synthetic.veblenYoung (data r) b.ready
    ((H.local_card p.mark).trans b.ambient) (b.ready.mass many big) h
  exact fromLayout b r big e.val e.property

end QIso.SourcePlan

