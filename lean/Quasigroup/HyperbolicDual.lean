import Quasigroup.HyperbolicGroup

/-! A dimension argument for finding two compatible vectors after two lists of independent linear tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix Module Submodule LinearMap
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {J : Type w} [Fintype J] {L : Type z} [Fintype L]

def dot : (J → K) →ₗ[K] Dual K (J → K) where
  toFun a := {
    toFun b := a ⬝ᵥ b
    map_add' _ _ := dotProduct_add _ _ _
    map_smul' _ _ := dotProduct_smul _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => add_dotProduct _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => smul_dotProduct _ _ _

theorem dot_inj : Function.Injective (dot (J := J) (K := K)) := by
  intro x y t
  funext i
  have a : x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 :=
    DFunLike.congr_fun t (Pi.single i 1)
  simpa only [dotProduct_single,mul_one] using a

theorem dot_onto : Function.Surjective (dot (J := J) (K := K)) := by
  intro f
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  apply LinearMap.ext
  intro x
  change (∑ i, f (Pi.single i 1) * x i) = f x
  conv_rhs => rw [← Finset.univ_sum_single x,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (Pi.single i (x i) : J → K) = x i • (Pi.single i 1 : J → K) := by
    ext j
    by_cases h : j = i
    · subst j; simp
    simp [h]
  rw [e,map_smul,smul_eq_mul,mul_comm]

def tests (t : L → J → K) : (J → K) →ₗ[K] (L → K) :=
  LinearMap.pi fun i => dot (t i)

theorem dimension (t : L → J → K) :
    Fintype.card J ≤ finrank K (ker (tests t)) + Fintype.card L := by
  have h := (tests t).finrank_range_add_finrank_ker
  have t := finrank_le (LinearMap.range (tests t))
  rw [finrank_pi] at h t
  omega

theorem witness (U W : Submodule K (J → K))
    (big : Fintype.card J < finrank K U + finrank K W) :
    ∃ x ∈ U, ∃ y ∈ W, x ⬝ᵥ y ≠ 0 := by
  by_contra! bad
  let f := (dot.comp U.subtype).codRestrict W.dualAnnihilator
    (fun x => (mem_dualAnnihilator _).mpr (bad _ x.property))
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext (dot_inj (congrArg (fun z : W.dualAnnihilator => z.val) e))
  have a := finrank_le_finrank_of_injective inj
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_pi] at b
  omega

end QIso.Hyperbolic

