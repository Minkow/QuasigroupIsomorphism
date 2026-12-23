import Quasigroup.TrimPolar
import Quasigroup.WittRecover

/-! Label both halves by the same finite ordinal. Reindexing preserves the polarization and any marked quadratic form. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Trim
open Subgroup Parabolic Hyperbolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I] {s : Shape K}

open Module
variable {X : Type u} [AddCommGroup X] [Module K X]
  {n : ℕ} {O : Polar.Model K X} (C : Polar.Chart O n)
set_option maxHeartbeats 520000

def labels : Fin n ≃ C.I := (Fintype.equivFinOfCardEq C.size).symm

def row : (C.I → K) ≃ₗ[K] (Fin n → K) where
  toFun x := x ∘ labels C
  invFun y := y ∘ (labels C).symm
  left_inv x := funext fun _ => congrArg x ((labels C).apply_symm_apply _)
  right_inv y := funext fun _ => congrArg y ((labels C).symm_apply_apply _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def convert : V C.I K ≃ₗ[K] V (Fin n) K := (row C).prodCongr (row C)
def coord : X ≃ₗ[K] V (Fin n) K × C.W :=
  C.b.trans ((convert C).prodCongr (LinearEquiv.refl K _))

theorem half (x y : C.I → K) : O.s.half (row C x) (row C y) = O.s.half x y :=
  Equiv.sum_comp (labels C) (fun i => x i * O.s.σ (y i))

theorem value (x y : X) : O.B y x =
    O.s.form (coord C x).1 (coord C y).1 + C.L (coord C x).2 (coord C y).2 := by
  rw [C.value]
  congr 1
  change _ = O.s.half (row C (C.b x).1.1) (row C (C.b y).1.2) -
    O.s.η * O.s.half (row C (C.b x).1.2) (row C (C.b y).1.1)
  rw [half,half]
  rfl

theorem mark (e : O.marked = true) (x : X) :
    O.q x = singular (coord C x).1 + C.u (coord C x).2 := by
  rw [C.mark e]
  exact congrArg (· + C.u (C.b x).2)
    (Equiv.sum_comp (labels C) (fun i => (C.b x).1.1 i * (C.b x).1.2 i)).symm

end QIso.Trim

