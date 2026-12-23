import Quasigroup.SLReindex
import Mathlib.LinearAlgebra.Determinant

/-! Given a special linear group on the first summand, its
embedding is exactly the pointwise stabilizer of a basis and
the coordinate functionals of the other summand. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

structure Block (P : Subgroup (SpecialLinearGroup N K)) where
  M : Type
  [size : Fintype M]
  [equality : DecidableEq M]
  s : ℕ
  e : ((M → K) × (Fin s → K)) ≃ₗ[K] (N → K)
  full : ∀ g : SpecialLinearGroup M K, ∃ h ∈ P,
    ∀ v w, h.val *ᵥ e (v,w) = e (g.val *ᵥ v,w)

namespace Block
attribute [instance] size equality
variable (B : Block P)

theorem dimension : Fintype.card B.M + B.s = Fintype.card N := by
  have a := B.e.finrank_eq
  rw [finrank_prod,finrank_pi,finrank_pi,Fintype.card_fin,finrank_pi] at a
  exact a

def coord (g : SpecialLinearGroup N K) :=
  B.e.symm.toLinearMap.comp ((Matrix.toLin' g.val).comp B.e.toLinearMap)

theorem det_coord (g : SpecialLinearGroup N K) : LinearMap.det (B.coord g) = 1 := by
  have h : LinearMap.det (B.coord g) = LinearMap.det (Matrix.toLin' g.val) :=
    LinearMap.det_conj (Matrix.toLin' g.val) B.e.symm
  rw [h,←LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
  exact g.property

def vectors (j : Fin B.s) := B.e (0,Pi.single j 1)

def forms (j : Fin B.s) : (N → K) →ₗ[K] K :=
  (LinearMap.proj j).comp ((LinearMap.snd K _ _).comp B.e.symm.toLinearMap)

variable {g : SpecialLinearGroup N K}
theorem fixed_all (fix : ∀ j, g.val *ᵥ B.vectors j = B.vectors j) (w : Fin B.s → K) :
    B.coord g (0,w) = (0,w) := by
  have atom (i : Fin B.s) (c : K) : B.coord g (0,Pi.single i c) = (0,Pi.single i c) := by
    have h : B.coord g (0,Pi.single i 1) = (0,Pi.single i 1) :=
      (congrArg B.e.symm (fix i)).trans (B.e.symm_apply_apply _)
    have e : ((0,Pi.single i c) : (B.M → K) × (Fin B.s → K)) = c • (0,Pi.single i 1) := by
      apply Prod.ext
      · exact (smul_zero c).symm
      funext j
      simp [Pi.single_apply]
    rw [e,map_smul,h]
  have e : ((0,w) : (B.M → K) × (Fin B.s → K)) =
      ∑ j, (0,Pi.single j (w j)) := by
    let f := LinearMap.inr K (B.M → K) (Fin B.s → K)
    change f w = ∑ j, f (Pi.single j (w j))
    rw [←map_sum,Finset.univ_sum_single]
  rw [e,map_sum]
  exact Finset.sum_congr rfl (fun i _ => atom i _)

def first (g : SpecialLinearGroup N K) : (B.M → K) →ₗ[K] (B.M → K) :=
  (LinearMap.fst K _ _).comp ((B.coord g).comp (LinearMap.inl K _ _))

theorem separate (fix : ∀ j, g.val *ᵥ B.vectors j = B.vectors j)
    (keep : ∀ j v, B.forms j (g.val *ᵥ v) = B.forms j v) :
    B.coord g = (B.first g).prodMap LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  have second : (B.coord g (x,0)).2 = 0 := by
    funext j
    have t := keep j (B.e (x,0))
    change _ = (B.e.symm (B.e (x,0))).2 j at t
    rw [B.e.symm_apply_apply] at t
    exact t
  have e : (x,y) = (x,0)+(0,y) := by simp
  change B.coord g (x,y) = ((B.coord g (x,0)).1,y)
  rw [e,map_add,B.fixed_all fix]
  exact Prod.ext (add_zero _) (by rw [Prod.snd_add,second,zero_add])

theorem stabilizer (fix : ∀ j, g.val *ᵥ B.vectors j = B.vectors j)
    (keep : ∀ j v, B.forms j (g.val *ᵥ v) = B.forms j v) : g ∈ P := by
  have eq := B.separate fix keep
  have d := B.det_coord g
  rw [eq,det_prodMap,det_id,mul_one] at d
  let f : SpecialLinearGroup B.M K := ⟨toMatrix' (B.first g), by rw [det_toMatrix',d]⟩
  obtain ⟨a,ha,acts⟩ := B.full f
  have j : a = g := by
    apply Subtype.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨⟨x,y⟩,rfl⟩ := B.e.surjective v
    rw [Matrix.toLin'_apply,acts]
    apply B.e.symm.injective
    rw [B.e.symm_apply_apply]
    change (toMatrix' (B.first g) *ᵥ x,y) = B.coord g (x,y)
    rw [←Matrix.toLin'_apply,Matrix.toLin'_toMatrix',eq]
    rfl
  exact j ▸ ha

end Block
end QIso.SmallIndex
