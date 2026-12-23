import Quasigroup.CornerOutline

/-! Construct the frame from orthogonal integral projections. Each
column is obtained from a single reference index by a signed swap. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
local notation "P" => projection ρ d z
variable [Fintype I]

def residual (ρ : C →* R) (d : I → C) (z : ℤ) := (1:R) - ∑ i, projection ρ d z i

namespace Tests
variable (h : Tests ρ d z)
include h

theorem column (i : I) : residual ρ d z * P i = 0 := by
  rw [residual,sub_mul,one_mul,Finset.sum_mul,Finset.sum_eq_single i,h.sq,sub_self]
  · exact fun _ _ n => h.zero n
  simp

theorem row (i : I) : P i * residual ρ d z = 0 := by
  rw [residual,mul_sub,mul_one,Finset.mul_sum,Finset.sum_eq_single i,h.sq,sub_self]
  · exact fun _ _ n => h.zero n.symm
  simp

end Tests

structure Coordinates (ρ : C →* R) (d : I → C) (z : ℤ) (X : I → I → C) where
  h : Tests ρ d z
  a : Arrows d X
  room : Three I
  base : I

namespace Coordinates
variable (c : Coordinates ρ d z X)

def embed (i : I) := P i * ρ (swapWord X i c.base)
def read (i : I) := ρ (swapWord X c.base i) * P i

omit [Fintype I] in
theorem project (i : I) : c.embed i * c.read i = P i := by
  rw [embed,read,←c.a.reverse i c.base,←mul_assoc,mul_assoc (P i),←map_mul,
    mul_inv_cancel,map_one,mul_one,c.h.sq]

def frame : Frame R I where
  o := residual ρ d z
  f := c.embed
  g := c.read
  og i := by rw [read,mul_assoc,c.h.row,mul_zero]
  of' i := by rw [embed,←mul_assoc,c.h.column,zero_mul]
  disjoint i j e := by
    rw [read,embed,←mul_assoc,mul_assoc _ (P i),c.h.zero e,mul_zero,zero_mul]
  complete := by
    simp only [c.project,residual,sub_add_cancel]
  fresh := c.room

theorem factor (i : I) : c.frame.f i * c.frame.g i = P i := c.project i

theorem full (i : I) : P i*c.frame.f i = c.frame.f i := by
  change P i*c.embed i = c.embed i
  rw [embed,←mul_assoc,c.h.sq]

theorem dual (i : I) : c.frame.g i*P i = c.frame.g i := by
  change c.read i*P i = c.read i
  rw [read,mul_assoc,c.h.sq]

theorem off (e : i ≠ j) : P i*c.frame.f j = 0 := by
  rw [←c.factor i,mul_assoc,c.frame.disjoint _ _ e,mul_zero]

theorem away (e : i ≠ j) : c.frame.g i*P j = 0 := by
  rw [←c.factor j,←mul_assoc,c.frame.disjoint _ _ e,zero_mul]

end Coordinates

end QIso.Corners
