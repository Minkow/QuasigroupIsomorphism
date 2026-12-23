import Quasigroup.MatrixSlots

/-! A nonzero representation is a direct sum of equal copies of
the first slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixModule
open Module Matrix
universe u v w
variable {K : Type u} [Field K] {A : Type v} [Ring A] [Algebra K A]
    {W : Type w} [AddCommGroup W] [Module K W] (ρ : A →ₐ[K] End K W)
    {m : ℕ} [NeZero m] (E : Matrix (Fin m) (Fin m) K ≃ₐ[K] A)

theorem select (i : Fin m) (f : Fin m → U ρ E) :
    project ρ E i (∑ j, enter ρ E j (f j)) = f i := by
  rw [map_sum,Fintype.sum_eq_single i,back]
  exact fun j ne => disjoint _ _ ne.symm _

def coordinates : W ≃ₗ[K] (Fin m → U ρ E) where
  toFun x i := project ρ E i x
  invFun y := ∑ i, enter ρ E i (y i)
  left_inv := restore ρ E
  right_inv y := funext fun i => select ρ E i y
  map_add' x y := funext fun i => map_add (project ρ E i) x y
  map_smul' c x := funext fun i => map_smul (project ρ E i) c x

theorem size [Finite W] : finrank K W = m * finrank K (U ρ E) := by
  letI : FiniteDimensional K (U ρ E) := Module.Finite.of_finite
  rw [(coordinates ρ E).finrank_eq,finrank_pi_fintype]
  simp

theorem nonempty [Nontrivial W] : Nontrivial (U ρ E) := by
  by_contra h
  letI := not_nontrivial_iff_subsingleton.mp h
  have w : Subsingleton W := (coordinates ρ E).injective.subsingleton
  exact false_of_nontrivial_of_subsingleton W

theorem determine {g h : End K W}
    (agree : ∀ i : Fin m, ∀ u : U ρ E, g (enter ρ E i u) = h (enter ρ E i u)) : g = h := by
  apply LinearMap.ext
  intro x
  rw [← restore ρ E x,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => agree i _)

def repeatMap (f : End K (U ρ E)) : End K W :=
  ∑ i, (enter ρ E i).comp (f.comp (project ρ E i))

theorem repeat_enter (f : End K (U ρ E)) (i : Fin m) (u : U ρ E) :
    repeatMap ρ E f (enter ρ E i u) = enter ρ E i (f u) := by
  rw [repeatMap,LinearMap.sum_apply,Fintype.sum_eq_single i]
  · simp only [LinearMap.comp_apply,back]
  intro j ne
  simp only [LinearMap.comp_apply,disjoint ρ E ne,map_zero]

theorem project_repeat (f : End K (U ρ E)) (i : Fin m) (v : W) :
    project ρ E i (repeatMap ρ E f v) = f (project ρ E i v) := by
  rw [repeatMap,LinearMap.sum_apply]
  exact select ρ E i (fun j => f (project ρ E j v))

end QIso.MatrixModule
