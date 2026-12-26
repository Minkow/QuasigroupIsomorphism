import Supplement.PolarPair.Weights
import Supplement.PolarPair.Simple

/-!
# Consequences of having the embedded special linear group
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}
open Trim Hyperbolic
variable {n : ℕ} (C : Chart O n) {i j : Fin n}
open Matrix
local notation "SL" => Matrix.SpecialLinearGroup (Fin n) K
open Steinberg BlockTest.Standard
attribute [local instance] naturalAction
variable {A : Matrix.SpecialLinearGroup (Fin n) K} {σ : Equiv.Perm (Fin n)} {f : Fin n → Kˣ}
  {room : 5 ≤ Fintype.card (Fin n)}

def ContainsLinear (H : Subgroup (V ≃ₗ[K] V)) := ∀ A : SL, linear C A ∈ H

variable {C}
theorem elementary_E (ij : i ≠ j) (a : K) :
    linear C (BlockTest.move K ij a) (E C j) = E C j + a • E C i := by
  rw [elementary_step C ij a,step,FE,if_pos rfl,one_smul,O.B.scale_left,EE,
    mul_zero,mul_zero,zero_smul,add_zero]

theorem elementary_fixed_E (ij : i ≠ j) (a : K) {k : Fin n} (jk : j ≠ k) :
    linear C (BlockTest.move K ij a) (E C k) = E C k := by
  apply (elementary_step C ij a).slide.fixes
  · rw [FE,if_neg jk]
  rw [O.B.scale_left,EE,mul_zero]

theorem elementary_fixed_F (ij : i ≠ j) (a : K) {k : Fin n} (ik : i ≠ k) :
    linear C (BlockTest.move K ij a) (F C k) = F C k := by
  apply (elementary_step C ij a).slide.fixes (FF _ _ _)
  rw [O.B.scale_left,EF,if_neg ik,mul_zero]

theorem ContainsLinear.mixed (l : ContainsLinear C H) (ij : i ≠ j) : Roots H O (F C j) (E C i) :=
  fun a => ⟨_,l _,elementary_step C ij a⟩

theorem ContainsLinear.positive (l : ContainsLinear C H) (ij : i ≠ j) :
    Roots H O (E C i) (F C j) := (l.mixed ij).symm

variable (l : ContainsLinear C H) (size : 5 ≤ n)
include l size

theorem ContainsLinear.send_E (i j : Fin n) :
    ∃ g ∈ H, g ∈ fullGroup O ∧ g (E C i) = E C j := by
  by_cases e : i = j
  · subst j
    exact ⟨1,H.one_mem,(fullGroup O).one_mem,rfl⟩
  have u : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  let A := (LinearPair.std K u).turn e (-1)
  refine ⟨linear C A,l A,linear_iso C size A,?_⟩
  rw [on_E C ((LinearPair.std K u).turn_weight e (-1)),Equiv.swap_apply_left]
  simp [signs]

theorem ContainsLinear.scale_E (i : Fin n) (a : K) (nz : a ≠ 0) :
    ∃ g ∈ H, g ∈ fullGroup O ∧ g (E C i) = a • E C i := by
  have u : 5 ≤ Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  obtain ⟨j,h,_⟩ := Coefficient.pick4 u i i i i
  let A := (LinearPair.std K u).torus h.symm (Units.mk0 a nz)
  refine ⟨linear C A,l A,linear_iso C size A,?_⟩
  rw [on_E C ((LinearPair.std K u).torus_weight h.symm _)]
  simp [scalars]

end QIso.Supplement.PolarPair
