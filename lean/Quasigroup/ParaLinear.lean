import Quasigroup.ParaParameters

/-! Preserving the field-valued form forces linearity over the full
field, even though the ambient action is only given additively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

omit [DecidableEq I] in
theorem form_scale (s : Shape K) (x y : V I K) (c : K) :
    s.form x (c • y) = s.σ c * s.form x y := by
  simp only [Shape.form,Prod.smul_fst,Prod.smul_snd,scalar,smul_eq_mul]
  ring

theorem ext_form {x y : V I K} (e : ∀ v, s.form v x = s.form v y) : x = y := by
  by_contra h
  obtain ⟨v,q⟩ := s.onto_form (sub_ne_zero.mpr h) 1
  have l := s.add_form v (x-y) y
  rw [sub_add_cancel,q,e] at l
  exact one_ne_zero (add_eq_right.mp l.symm)

include B in
theorem linear (g : G) (c : K) (y : V I K) : g • (c • y) = c • g • y := by
  apply ext_form (s := s)
  intro x
  obtain ⟨u,rfl⟩ := MulAction.surjective g x
  rw [B.isometry,form_scale,form_scale,B.isometry]

def firstMap (g : G) : (I → K) →ₗ[K] (I → K) where
  toFun x := (g • (x, (0 : I → K))).1
  map_add' x y := by
    rw [show (x+y,(0 : I → K)) = (x,0)+(y,0) by simp,smul_add]; rfl
  map_smul' c x := by
    rw [show (c • x,(0 : I → K)) = c • (x,0) by simp,B.linear]; rfl

def crossMap (g : G) : (I → K) →ₗ[K] (I → K) where
  toFun y := (g • ((0 : I → K),y)).1
  map_add' x y := by
    rw [show ((0 : I → K),x+y) = (0,x)+(0,y) by simp,smul_add]; rfl
  map_smul' c x := by
    rw [show ((0 : I → K),c • x) = c • (0,x) by simp,B.linear]; rfl

def leftMatrix (g : G) := LinearMap.toMatrix' (B.firstMap g)
def crossMatrix (g : G) := LinearMap.toMatrix' (B.crossMap g)

theorem leftMatrix_apply (g : G) (x : I → K) :
    B.leftMatrix g *ᵥ x = (g • (x, (0 : I → K))).1 := by
  rw [leftMatrix,LinearMap.toMatrix'_mulVec]
  rfl

theorem crossMatrix_apply (g : G) (x : I → K) :
    B.crossMatrix g *ᵥ x = (g • ((0 : I → K),x)).1 := by
  rw [crossMatrix,LinearMap.toMatrix'_mulVec]
  rfl

end Frame
end QIso.Parabolic
