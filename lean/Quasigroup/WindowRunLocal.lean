import Quasigroup.WindowRunAgreement

/-! Realize a new window of radius 4r from any procedure agreeing with the observation equality through length 8r. Its values on longer inputs are irrelevant. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}

structure Local (W : Window G) (r : ℕ) (read : G → G) : Prop where
  fits : 4*r ≤ W.radius
  valid : ∀ {x y}, W.size x ≤ 8*r → W.size y ≤ 8*r →
    (W.view x = W.view y ↔ read x = read y)

namespace Local
variable {read : G → G} (e : Local W r read)

def window : Window G where
  radius := 4*r
  size := W.size
  view := read
  zero := W.zero
  add := W.add
  neg := W.neg
  scale := W.scale
  translate x y a hx hy ha := by
    rw [← e.valid ((W.add x a).trans (by omega)) ((W.add y a).trans (by omega)),
      ← e.valid (hx.trans (by omega)) (hy.trans (by omega))]
    exact W.translate _ _ _ (hx.trans e.fits) (hy.trans e.fits) (ha.trans e.fits)
  linear n x y hx hy h := (e.valid ((W.scale n x).trans (by omega))
      ((W.scale n y).trans (by omega))).mp
    (W.linear _ _ _ (hx.trans e.fits) (hy.trans e.fits)
      ((e.valid (hx.trans (by omega)) (hy.trans (by omega))).mpr h))

theorem agrees : Agreement W e.window r :=
  ⟨e.fits,le_rfl,rfl,fun hx hy => e.valid (hx.trans (by omega)) (hy.trans (by omega))⟩

end Local

end QIso.WindowRun

