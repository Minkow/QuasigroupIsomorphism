import Quasigroup.FlagBudgetFuel
import Quasigroup.FlagShearAlternative

/-! One successive quotient of a flag, over its original prime. Extend the quotient map to the ambient space and fix a linear section on this interval. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}

abbrev Flat (B : Axis.{u}) := Submodule (ZMod B.p) B.V

structure Slice (B : Axis.{u}) where
  lo : Flat B
  hi : Flat B
  lt : lo < hi

namespace Slice
variable (D : Slice B)

abbrev inner := D.lo.comap D.hi.subtype
abbrev Q := ↥D.hi ⧸ D.inner

instance : Finite D.Q := Finite.of_surjective _ D.inner.mkQ_surjective

def axis : Axis.{u} := ⟨D.Q,B.p,B.prime,fun x => by
  rw [← Nat.cast_smul_eq_nsmul (ZMod B.p),ZMod.natCast_self,zero_smul]⟩

def retract : B.V →ₗ[ZMod B.p] D.hi :=
  (D.hi.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.hi.subtype_injective)).choose

theorem retracts (x : D.hi) : D.retract x = x :=
  LinearMap.congr_fun (D.hi.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.hi.subtype_injective)).choose_spec x

def sectionMap : D.Q →ₗ[ZMod B.p] D.hi :=
  (D.inner.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.inner.mkQ_surjective)).choose

theorem right (x : D.Q) : D.inner.mkQ (D.sectionMap x) = x :=
  LinearMap.congr_fun (D.inner.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr D.inner.mkQ_surjective)).choose_spec x

def read : B.V →+ D.axis.V := (D.inner.mkQ.comp D.retract).toAddMonoidHom
def write : D.axis.V →+ B.V := (D.hi.subtype.comp D.sectionMap).toAddMonoidHom

theorem write_in (x : D.axis.V) : D.write x ∈ D.hi := (D.sectionMap x).property

theorem read_write (x : D.axis.V) : D.read (D.write x) = x := by
  change D.inner.mkQ (D.retract (D.sectionMap x)) = x
  rw [retracts,right]

theorem read_zero {x : B.V} (h : x ∈ D.hi) : D.read x = 0 ↔ x ∈ D.lo := by
  let a : D.hi := ⟨x,h⟩
  change D.inner.mkQ (D.retract a) = 0 ↔ _
  rw [retracts]
  exact Submodule.Quotient.mk_eq_zero D.inner

theorem vanishes {x : B.V} (h : x ∈ D.lo) : D.read x = 0 :=
  (D.read_zero (D.lt.le h)).mpr h

theorem residue {x : B.V} (h : x ∈ D.hi) : x-D.write (D.read x) ∈ D.lo := by
  rw [← D.read_zero (D.hi.sub_mem h (D.write_in _)),map_sub,read_write,sub_self]

end Slice

end QIso.FlagFrame

