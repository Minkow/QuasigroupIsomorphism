import Quasigroup.SteinbergVector
import Quasigroup.SteinbergDiagonal

/-! An interchange sends one coordinate line to another and the exposed scalar stays a unit. -/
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

theorem point (q : Weights E x σ f) (i : N) (t : Kˣ) :
    E.π x • (Pi.single i (t:K) : N → K) =
      (Pi.single (σ i) ((f i*t:Kˣ):K) : N → K) := by
  funext j
  obtain ⟨k,rfl⟩ := σ.surjective j
  rw [q]
  by_cases ki : k = i
  · subst k
    rw [Pi.single_eq_same,Pi.single_eq_same,Units.val_mul]
  rw [Pi.single_eq_of_ne ki,Pi.single_eq_of_ne (σ.injective.ne ki),mul_zero]

theorem point_diag (ij : i ≠ j) (s : Kˣ) : E.π (E.torus ij s) • Special.axis K i =
    (Pi.single i (s:K) : N → K) := by
  simpa only [scalars,if_true,Equiv.refl_apply,mul_one,Units.val_one,Special.axis] using
    E.point (E.torus_weight ij s) i 1

theorem point_turn (ij : i ≠ j) (s t : Kˣ) :
    E.π (E.turn ij s) • (Pi.single j (t:K) : N → K) =
      (Pi.single i ((s*t:Kˣ):K) : N → K) := by
  simpa [signs,ij.symm] using E.point (E.turn_weight ij s) j t

end Cover

end QIso.Steinberg

