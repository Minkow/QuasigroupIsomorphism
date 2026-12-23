import Quasigroup.ParaVacancy

/-! The two halves of the split space carry the natural and the twisted
contragredient actions. Keep track of both the changed row and the changed input. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

inductive Side
  | pos | neg
  deriving DecidableEq

namespace Side
variable (a : Side) (s : Shape K)

def dst (k i : I) := match a with
  | .pos => k
  | .neg => i

def src (k i : I) := match a with
  | .pos => i
  | .neg => k

def coeff (t : K) := match a with
  | .pos => t
  | .neg => -s.σ t

def shear (k i : I) (t : K) : AddMonoid.End (I → K) where
  toFun v := v + Pi.single (a.dst k i) (a.coeff s t * v (a.src k i))
  map_zero' := by simp
  map_add' v w := by
    simp only [Pi.add_apply,mul_add,Pi.single_add]
    abel

abbrev vec (k i : I) (t : K) (v : I → K) := a.shear s k i t v

theorem vec_apply (k i : I) (t : K) (v : I → K) :
    a.vec s k i t v = v + Pi.single (a.dst k i) (a.coeff s t * v (a.src k i)) := rfl

theorem vec_matrix [Fintype I] (k i : I) (t : K) (v : I → K) :
    a.vec s k i t v = transvection (a.dst k i) (a.src k i) (a.coeff s t) *ᵥ v := by
  rw [vec_apply,transvection,add_mulVec,one_mulVec,single_mulVec]
  rfl

theorem away (t : K) (v : I → K) (ne : j ≠ a.dst k i) : a.vec s k i t v j = v j := by
  rw [vec_apply,Pi.add_apply,Pi.single_eq_of_ne ne,add_zero]

theorem same (k i : I) (t : K) (v : I → K) :
    a.vec s k i t v (a.dst k i) = v (a.dst k i) + a.coeff s t * v (a.src k i) := by
  rw [vec_apply,Pi.add_apply,Pi.single_eq_same]

theorem fixed (t z : K) (ne : a.src k i ≠ j) :
    a.vec s k i t (Pi.single j z) = Pi.single j z := by
  rw [vec_apply,Pi.single_eq_of_ne ne,mul_zero,Pi.single_zero,add_zero]

theorem inv (ki : k ≠ i) (t : K) (v : I → K) :
    a.vec s k i (-t) (a.vec s k i t v) = v := by
  have h : a.src k i ≠ a.dst k i := by cases a; exact ki.symm; exact ki
  have e : a.coeff s (-t) = -a.coeff s t := by cases a <;> simp [coeff]
  rw [vec_apply,a.away s t v h,vec_apply,e,neg_mul,add_assoc,←Pi.single_add,
    add_neg_cancel,Pi.single_zero,add_zero]

end Side

end QIso.Parabolic
