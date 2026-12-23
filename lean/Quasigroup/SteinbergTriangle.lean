import Quasigroup.SteinbergRatio
import Quasigroup.SteinbergPoints

/-! Two interchanges shorten to one and a stabilizer factor. A return along the same edge leaves exactly one diagonal. -/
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

theorem back (ij : i ≠ j) (s : Kˣ) : E.turn ij.symm s = E.turn ij (-s⁻¹) := by
  rw [E.braid ij.symm s]
  simp only [turn,Units.val_neg,Units.val_inv_eq_inv_val,inv_neg,inv_inv,neg_neg]

theorem round_trip [Finite K] (ij : i ≠ j) (s t : Kˣ) :
    E.turn ij s * E.turn ij.symm t = E.torus ij (s*t) := by
  rw [E.back ij,E.pair,neg_neg,div_inv_eq_mul]

theorem triangle (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (s t : Kˣ) :
    E.turn ij s * E.turn jk t = E.turn ik (s*t) * E.turn ij s := by
  apply mul_inv_eq_iff_eq_mul.mp
  rw [←MulAut.conj_apply]
  simpa [signs,ij.symm,ik.symm,jk.symm,Equiv.swap_apply_of_ne_of_ne ik.symm jk.symm] using
    (E.turn_weight ij s).turn jk t

theorem platform_entry (ij : i ≠ j) (s : Kˣ) (hx : x ∈ E.base S i) :
    E.π (x * E.torus ij s) • Special.axis K i = (Pi.single i (s:K) : N → K) := by
  rw [map_mul,MulAction.mul_smul,E.point_diag,E.grid_fixed (Finset.notMem_erase i S) hx]

theorem platform_detect {ij : i ≠ j} (hx : E.platform S ij x)
    (q : E.π x • Special.axis K i = Special.axis K i) : x ∈ E.base S i := by
  obtain ⟨s,y,hy,rfl⟩ := hx
  rw [E.platform_entry ij s hy] at q
  have t := congrFun q i
  rw [Special.axis,Pi.single_eq_same,Pi.single_eq_same] at t
  have e : s = 1 := Units.ext t
  rw [e,E.identity,mul_one]
  exact hy

end Cover

end QIso.Steinberg

