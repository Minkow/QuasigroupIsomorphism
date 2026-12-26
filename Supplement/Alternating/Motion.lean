import Supplement.Alternating.Weights

/-!
# Eigenvalues detected by two displacements

The averaging argument only uses that the order is invertible.
Oddness will be used separately, to distinguish inverse weights.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Finset
universe u v w
variable {C : Type u} [Field C] {Z : Type v} [AddCommGroup Z] [Module C Z]
  {I : Type w} {k : ℕ}

def delta (x : Z ≃ₗ[C] Z) := x.toLinearMap - LinearMap.id

theorem delta_apply (x : Z ≃ₗ[C] Z) (z : Z) : delta x z = x z - z := rfl

theorem delta_free (x : Z ≃ₗ[C] Z) (h : x ^ k = 1) (nz : (k : C) ≠ 0)
    {v : Z} (inRange : v ∈ LinearMap.range (delta x)) (ne : v ≠ 0) : x v ≠ v := by
  intro fix
  obtain ⟨z,rfl⟩ := inRange
  have step (n : ℕ) : (x^n) z = z + n • delta x z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',LinearEquiv.mul_apply,ih,map_add,map_nsmul,fix,succ_nsmul,
        add_comm (n • delta x z),←add_assoc,delta_apply,add_sub_cancel]
  have t := step k
  rw [h] at t
  change z = z + k • delta x z at t
  have u : (k : C) • delta x z = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact add_left_cancel (t.symm.trans (add_zero z).symm)
  exact ne ((smul_eq_zero.mp u).resolve_left nz)

theorem delta_commute {x y : Z ≃ₗ[C] Z} (c : ∀ z, x (y z) = y (x z)) (z : Z) :
    x (delta y z) = delta y (x z) := by
  rw [delta_apply,map_sub,c,delta_apply]

theorem pair_weight [Fintype I] [IsAlgClosed C] [FiniteDimensional C Z]
    (X : I → Z ≃ₗ[C] Z) (per : ∀ i, X i ^ k = 1) (good : (k : C) ≠ 0)
    (comm : ∀ i j z, X i (X j z) = X j (X i z))
    (i j : I) (motion : ∃ v, delta (X i) (delta (X j) v) ≠ 0) :
    ∃ (v : Z) (a : I → C), v ≠ 0 ∧ (∀ t, X t v = a t • v) ∧ a i ≠ 1 ∧ a j ≠ 1 := by
  let U := LinearMap.range ((delta (X i)).comp (delta (X j)))
  have st (l : I) (u : Z) (hu : u ∈ U) : X l u ∈ U := by
    obtain ⟨v,rfl⟩ := hu
    exact ⟨X l v,by rw [LinearMap.comp_apply,LinearMap.comp_apply,
      delta_commute (comm l i),delta_commute (comm l j)]⟩
  obtain ⟨w,nw⟩ := motion
  obtain ⟨v,m,n,e⟩ := common (fun t => (X t).toLinearMap) comm univ U
    ⟨_,⟨w,rfl⟩,nw⟩ st
  choose a h using fun i => e i (mem_univ _)
  change ∀ t, X t v = a t • v at h
  refine ⟨v,a,n,h,?_,?_⟩
  · intro eq
    obtain ⟨z,hz⟩ := m
    exact delta_free _ (per i) good ⟨_,hz⟩ n (by rw [h,eq,one_smul])
  intro eq
  apply delta_free _ (per j) good _ n (by rw [h,eq,one_smul])
  obtain ⟨z,rfl⟩ := m
  refine ⟨delta (X i) z,?_⟩
  rw [LinearMap.comp_apply,delta_apply (X j),delta_commute (comm j i),
    ←map_sub,←delta_apply]

end QIso.Supplement.Alternating
