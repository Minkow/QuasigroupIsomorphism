import Quasigroup.WindowRunSeeds
import Quasigroup.WindowRunLayout
import Quasigroup.PositiveExit

/-! Only the earlier geometric completion remains a witness here. The frame, characteristic, word test, minimizing table and covering block have fixed rules once the local data are listed. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Rank Geometry.Probe Geometry.FSize Geometry.ZScale
variable {α : Type u} [Fintype α] {X : Type v} [DecidableEq X] [Fintype X]
    {P : Table α} {A : Finset X} {z n M : ℕ}
    (vy : VeblenYoung.{v}) (G : OrbitData P X (ZScale.bound z) M)

def prepare (ready : Ready n z) (sub : Fintype.card α ≤ n)
    (mass : (n : ℝ)^density z ≤ A.card) (h : G.accepts A) :
    {L : G.Output A vy // L.U.other = neutral A (B z) (ZScale.bound z)} := by
  have dim := lower ready.largeZ.pos
  have large := ZScale.positive ready.largeZ.pos
  have e := G.complete_geometry dim large
    ((Real.rpow_le_rpow (by positivity) (by exact_mod_cast sub) large.le).trans mass)
    ready.largeZ.size (ready.enough_points mass) h
  let U := e.choose
  let S := seeds U.F (by decide)
  exact ⟨layout vy U S (by omega) ready.largeZ.size ready.largeZ.enough,e.choose_spec⟩

end QIso.WindowRun

