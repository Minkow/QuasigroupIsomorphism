import Quasigroup.SLGenerate
import Quasigroup.BlockRoots
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Read the natural special linear action in blocks of possibly
different sizes. No isomorphism test on abstract groups is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Standard
open Matrix
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
  {J : I → Type w} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  {i j : I}

abbrev Part (K : Type u) (J : I → Type w) (i : I) := J i → K
abbrev Space (K : Type u) (J : I → Type w) := Blocks (Part K J)
abbrev GroupOf (K : Type u) [Field K] (J : I → Type w) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] := SpecialLinearGroup (Sigma J) K
abbrev rearrange (K : Type u) [Field K] (J : I → Type w) :
    (Sigma J → K) ≃ₗ[K] Space K J := LinearEquiv.piCurry K (fun _ _ => K)

def action (K : Type u) [Field K] (J : I → Type w) [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] : DistribMulAction (GroupOf K J) (Space K J) where
  smul g x := rearrange K J (g.val *ᵥ (rearrange K J).symm x)
  one_smul x := by
    change rearrange K J ((1 : Matrix _ _ _) *ᵥ _) = _
    rw [one_mulVec,LinearEquiv.apply_symm_apply]
  mul_smul g h x := by
    change rearrange K J ((g.val*h.val) *ᵥ _) =
      rearrange K J (g.val *ᵥ (rearrange K J).symm (rearrange K J (h.val *ᵥ _)))
    rw [LinearEquiv.symm_apply_apply,mulVec_mulVec]
  smul_add g x y := by
    change rearrange K J (g.val *ᵥ (rearrange K J).symm (x+y)) = _
    rw [map_add,mulVec_add,map_add]
    rfl
  smul_zero g := by
    change rearrange K J (g.val *ᵥ (rearrange K J).symm 0) = _
    rw [map_zero,mulVec_zero,map_zero]

attribute [local instance] action

theorem acts (g : GroupOf K J) (x : Space K J) :
    g • x = rearrange K J (g.val *ᵥ (rearrange K J).symm x) := rfl

theorem faith : Function.Injective (rep (G := GroupOf K J) (Space K J)) := by
  intro g h e
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : Sigma J → K := Pi.single i 1
  have t : g • rearrange K J v = h • rearrange K J v :=
    DFunLike.congr_fun (congrArg Units.val e) _
  rw [acts,acts,LinearEquiv.symm_apply_apply] at t
  exact (rearrange K J).injective t

omit [Fintype I] [∀ i, Fintype (J i)] in
theorem read_single (i : I) (a : J i) (x : K) :
    rearrange K J (Pi.single ⟨i,a⟩ x) = Pi.single i (Pi.single a x) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same]
    funext b
    change (Pi.single (⟨i,a⟩ : Sigma J) x : Sigma J → K) ⟨i,b⟩ = _
    simp [Pi.single_apply]
  rw [Pi.single_eq_of_ne h]
  funext b
  change (Pi.single (⟨i,a⟩ : Sigma J) x : Sigma J → K) ⟨j,b⟩ = 0
  exact Pi.single_eq_of_ne (fun e => h (congrArg Sigma.fst e)) _

theorem elementary (a : J i) (b : J j) (h : (⟨i,a⟩ : Sigma J) ≠ ⟨j,b⟩)
    (c : K) (v : Space K J) :
    move K h c • v = v + Pi.single i (Pi.single a (c * v j b)) := by
  rw [acts]
  change rearrange K J (transvection _ _ _ *ᵥ _) = _
  rw [transvection,add_mulVec,one_mulVec,map_add,LinearEquiv.apply_symm_apply,single_mulVec]
  exact congrArg (v + ·) (read_single i a (c * v j b))

end QIso.BlockTest.Standard
