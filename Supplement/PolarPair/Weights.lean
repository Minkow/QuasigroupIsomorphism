import Supplement.PolarPair.Levi

/-!
# The signed permutation and the diagonal on both halves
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

theorem on_E (u : Weights (LinearPair.std K room) A σ f) (i : Fin n) :
    linear C A (E C i) = (f i : K) • E C (σ i) := by
  apply (coord C).injective
  rw [linear,MonoidHom.comp_apply,Trim.entry,E,E,front_entry,map_smul,front_entry,
    Prod.smul_mk,smul_zero]
  refine Prod.ext ?_ rfl
  let r : Fin n → K := Pi.single i 1
  have z : Matrix.mulVec A.val r = (f i : K) • (Pi.single (σ i) 1 : Fin n → K) := by
    funext j
    obtain ⟨j,rfl⟩ := σ.surjective j
    have e : (Matrix.mulVec A.val r) (σ j) = (f j : K) * r j := u r j
    rw [e]
    by_cases t : j = i
    · subst j
      simp [r]
    simp [r,t]
  exact ((levi_tracks O.s A).left r).trans (Prod.ext z (smul_zero _).symm)

theorem on_F (u : Weights (LinearPair.std K room) A σ f) (i : Fin n) :
    linear C A (F C i) = (O.s.σ (f i : K))⁻¹ • F C (σ i) := by
  have j : 4 < n := by rw [Fintype.card_fin] at room; omega
  apply sub_eq_zero.mp
  apply O.B.reg
  intro v
  obtain ⟨x,rfl⟩ := (linear C A).surjective v
  rw [O.B.sub_left,(linear_iso C j A).1,O.B.scale_left,O.twist,map_inv₀,O.s.invol,
    read_F,read_F,linear,MonoidHom.comp_apply,Trim.entry,sub_eq_zero]
  have e : (levi O.s A ((coord C x).1)).1 = Matrix.mulVec A.val (coord C x).1.1 :=
    (levi_tracks O.s A).first _
  have t : (Matrix.mulVec A.val (coord C x).1.1) (σ i) = (f i : K) * (coord C x).1.1 i :=
    u (coord C x).1.1 i
  rw [e,t,inv_mul_cancel_left₀ (f i).ne_zero]

theorem scaled_E (u : Weights (LinearPair.std K room) A σ f) (i : Fin n) :
    ∃ c : K, c ≠ 0 ∧ linear C A (E C i) = c • E C (σ i) :=
  ⟨_,(f i).ne_zero,on_E C u i⟩

theorem scaled_F (u : Weights (LinearPair.std K room) A σ f) (i : Fin n) :
    ∃ c : K, c ≠ 0 ∧ linear C A (F C i) = c • F C (σ i) :=
  ⟨_,inv_ne_zero ((map_ne_zero _).mpr (f i).ne_zero),on_F C u i⟩

end QIso.Supplement.PolarPair
