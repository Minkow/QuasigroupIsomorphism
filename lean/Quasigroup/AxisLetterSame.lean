import Quasigroup.AxisLetterJoint
import Quasigroup.AxisWitnessSolve

/-! A concrete matching test from the menu already supplies every hypothesis about the lifts. The only remaining inputs here are the numerical bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

open AxisFrame AxisPlace AxisHold AxisScreen
variable {n δ r b₀ : ℕ} (many : ∀ j, 3*n ≤ 4*(D j).m)
    (amp : ∀ j, Ample n (pn j) δ r b₀)
    (room : Room δ a r) (fitK : 6*δ ≤ 12*b₀*r)

include many amp room fitK

theorem same (hit : ∀ i, pn (idx i) = p) (u : Same D large d idx p) :
    Covered (back π z ∘ u.t) p δ a (10812*b₀) := by
  let s := Finset.univ.filter (fun i => pn i = p)
  have mem (i) : i ∈ s ↔ pn i = p := by simp [s]
  have h : ∀ j, idx j ∈ s := fun j => (mem _).mpr (hit j)
  have pg (i) (m : i ∈ s) :
      IsPGroup p (localGroup π z i ⊓ (up π z).ker : Subgroup (square π z)) := by
    rw [←(mem i).mp m]
    exact d.radical i
  have ap : Ample n p δ r b₀ := (hit 0) ▸ amp (idx 0)
  have w := joint D large idx many hit (components (up_sur π z d.full) d.perfect (stage π z))
    h ap room fitK pg u.t u.pos u.at_slot u.comm u.order
  exact w.map (back π z)

end QIso.AxisLetter

