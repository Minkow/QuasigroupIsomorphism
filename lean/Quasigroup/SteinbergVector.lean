import Quasigroup.SteinbergGrid
import Quasigroup.SteinbergWeight

/-! What the projection does on a coordinate outside the source or target support. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover

theorem root_action (ij : i ≠ j) (a : K) (v : N → K) :
    E.π (E.root ij a) • v = v + Pi.single i (a * v j) := by
  rw [E.image,Special.action]

theorem grid_fixed (hi : i ∉ T) (hx : x ∈ E.grid S T) (b : K) :
    E.π x • (Pi.single i b : N → K) = (Pi.single i b : N → K) := by
  refine E.grid_induction (p := fun g => E.π g • (Pi.single i b : N → K) =
    (Pi.single i b : N → K)) (by simp) ?_ hx
  · intro k l hk hl kl a y _ ih
    have li : l ≠ i := by rintro rfl; contradiction
    rw [map_mul,MulAction.mul_smul,ih,E.root_action,Pi.single_eq_of_ne li,mul_zero,
      Pi.single_zero,add_zero]

theorem grid_axis (hi : i ∉ T) (hx : x ∈ E.grid S T) :
    E.π x • Special.axis K i = Special.axis K i := E.grid_fixed hi hx 1

theorem entry_fixed (hi : i ∉ S) (hx : x ∈ E.grid S T) (v : N → K) :
    (E.π x • v) i = v i := by
  refine E.grid_induction (p := fun g => (E.π g • v) i = v i)
    (by simp) ?_ hx
  · intro k l hk hl kl a y _ ih
    have ik : i ≠ k := by rintro rfl; contradiction
    rw [map_mul,MulAction.mul_smul,E.root_action,Pi.add_apply,Pi.single_eq_of_ne ik,
      add_zero,ih]

theorem pivot_fixed (hx : x ∈ E.col S i) (v : N → K) :
    (E.π x • v) i = v i := by
  refine E.col_induction (p := fun g => (E.π g • v) i = v i)
    (by simp) ?_ hx
  · intro k _ ki a y _ ih
    rw [map_mul,MulAction.mul_smul,E.root_action,Pi.add_apply,Pi.single_eq_of_ne ki.symm,
      add_zero,ih]

theorem row_fixed (hx : x ∈ E.row S i) (v : N → K) (ji : j ≠ i) :
    (E.π x • v) j = v j := E.entry_fixed (by simpa using ji) hx v

end Cover

end QIso.Steinberg

