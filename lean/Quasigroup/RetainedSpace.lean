import Quasigroup.RetainThree
import Quasigroup.SLRootFamily

/-! Coordinate the retained subspaces, putting the complement
last. Widen a small rectangular map by zero on the complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open BlockTest BlockTest.Standard Module LinearMap
universe u v w t
variable {K : Type u} [Field K] {E : Fin 3 → Type w}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {G : Type t} [Group G] [DistribMulAction G (Blocks E)] {i j k : Fin 3}
    {R : Roots K E G} {P : Subgroup G}

variable [∀ i, FiniteDimensional K (E i)] {U W : ∀ i, Submodule K (E i)} {r : ℕ}

namespace Retained
variable (h : Retained R P U W r)

abbrev indices (U : ∀ i, Submodule K (E i)) (i : Fin 3) := Fin (finrank K (U i))
abbrev rest (W : ∀ i, Submodule K (E i)) := ∀ i, W i

def part (i : Fin 3) : Part K (indices U) i ≃ₗ[K] U i :=
  (finBasis K (U i)).equivFun.symm

def bundle (i : Fin 3) : (Part K (indices U) i × W i) ≃ₗ[K] E i :=
  ((part i).prodCongr (LinearEquiv.refl K _)).trans (Submodule.prodEquivOfIsCompl _ _ (h.split i))

theorem full_block (i : Fin 3) (x : Part K (indices U) i) :
    h.bundle i (x,0) ∈ U i := by
  change (part (U := U) i x).val + (0 : E i) ∈ U i
  rw [add_zero]
  exact (part i x).property

theorem rest_block (i : Fin 3) (y : W i) : h.bundle i (0,y) = y.val := by
  change (part (U := U) i 0).val + y.val = _
  rw [map_zero]
  exact zero_add _

def place : (Space K (indices U) × rest W) ≃ₗ[K] Blocks E where
  toFun s i := h.bundle i (s.1 i,s.2 i)
  invFun v := (fun i => ((h.bundle i).symm (v i)).1,fun i => ((h.bundle i).symm (v i)).2)
  left_inv := by
    rintro ⟨x,y⟩
    simp
  right_inv v := funext (fun i => (h.bundle i).apply_symm_apply _)
  map_add' a b := funext (fun i => map_add (h.bundle i) (a.1 i,a.2 i) (b.1 i,b.2 i))
  map_smul' a b := funext (fun i => map_smul (h.bundle i) a (b.1 i,b.2 i))

variable (X : Part K (indices U) j →ₗ[K] Part K (indices U) i)

def extend : E j →ₗ[K] E i :=
  (h.bundle i).toLinearMap.comp ((LinearMap.inl K _ _).comp
    (X.comp ((LinearMap.fst K _ _).comp (h.bundle j).symm.toLinearMap)))

theorem extend_on (x : Part K (indices U) j) (y : W j) :
    h.extend X (h.bundle j (x,y)) = h.bundle i (X x,0) := by
  change h.bundle i (X (((h.bundle j).symm (h.bundle j (x,y))).1),0) = _
  rw [LinearEquiv.symm_apply_apply]

theorem extend_mem (ij : i ≠ j) : R.root i j ij (h.extend X) ∈ P := by
  apply h.full
  · intro d
    obtain ⟨⟨x,y⟩,rfl⟩ := (h.bundle j).surjective d
    rw [h.extend_on]
    exact h.full_block _ _
  intro d hd
  rw [←show h.bundle j (0,⟨d,hd⟩) = d from h.rest_block _ _,h.extend_on,map_zero]
  exact map_zero (h.bundle i)

theorem place_at (x : Space K (indices U)) (y : rest W) (k : Fin 3) :
    h.place (x,y) k = h.bundle k (x k,y k) := rfl

local instance : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a = b)

theorem extend_act (ij : i ≠ j) (x : Space K (indices U)) (y : rest W) :
    R.root i j ij (h.extend X) • h.place (x,y) = h.place (x+Pi.single i (X (x j)),y) := by
  rw [R.act]
  funext k
  rw [Pi.add_apply,h.place_at,h.place_at,h.place_at,Pi.add_apply]
  by_cases e : k = i
  · subst k
    rw [Pi.single_eq_same,Pi.single_eq_same,h.extend_on,←map_add,Prod.mk_add_mk,add_zero]
  rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,add_zero,add_zero]

end Retained
end QIso.SmallIndex
