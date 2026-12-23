import Quasigroup.FlagFrameStable

/-! Read any flag-preserving map on a quotient by conjugating with a fixed section. The formula is independent of the lift of a particular vector. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}

def induce (D : Slice B) (g : AddAut B.V) : D.axis.V →+ D.axis.V :=
  D.read.comp (g.toAddMonoidHom.comp D.write)

theorem at_read (h : D.Stable g) (m : x ∈ D.hi) :
    D.induce g (D.read x) = D.read (g x) := by
  have e := D.vanishes (h.lower (D.residue m))
  rw [map_sub,map_sub,sub_eq_zero] at e
  exact e.symm

theorem opposite (h : D.Stable g) (y : D.axis.V) :
    D.induce g⁻¹ (D.induce g y) = y := by
  change D.induce g⁻¹ (D.read (g (D.write y))) = _
  rw [at_read h.inv (h.upper (D.write_in _)),AddAut.apply_inv_self,read_write]

def motion (h : D.Stable g) : AddAut D.axis.V where
  toFun := D.induce g
  invFun := D.induce g⁻¹
  left_inv := opposite h
  right_inv := by simpa only [inv_inv] using opposite h.inv
  map_add' := map_add _

theorem read_motion (h : D.Stable g) (m : x ∈ D.hi) :
    motion h (D.read x) = D.read (g x) := at_read h m

theorem motion_fixed (h : D.Stable g) : motion h = 1 ↔ D.Quiet g := by
  constructor
  · intro k x hx
    rw [← D.read_zero (D.hi.sub_mem (h.upper hx) hx),map_sub,← read_motion h hx,k]
    exact sub_self _
  intro u
  apply AddEquiv.ext
  intro y
  have e := D.vanishes (u (D.write_in y))
  rw [map_sub,read_write,sub_eq_zero] at e
  exact e

theorem motion_mul (a : D.Stable g) (b : D.Stable f) :
    motion (a.mul b) = motion a * motion b := by
  apply AddEquiv.ext
  intro x
  change D.read (g (f (D.write x))) = motion a (D.read (f (D.write x)))
  rw [read_motion a (b.upper (D.write_in _))]

end Slice

end QIso.FlagFrame

