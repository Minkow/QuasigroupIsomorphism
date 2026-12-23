import Quasigroup.OrdinaryCoordinates
import Quasigroup.NormalWitness

/-! The effect of a matrix which changes only one row. All row arguments below use column vectors and left actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Matrix BlockTest BlockTest.Standard Subgroup
attribute [local instance] naturalAction
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
  {i j k l : I} {M : Subgroup (SpecialLinearGroup I K)}
  {x y : SpecialLinearGroup I K}

def axis (K : Type u) [Field K] (i : I) : I → K := Pi.single i 1

theorem entry (x : SpecialLinearGroup I K) (i j : I) : (x • axis K j) i = x.val i j := by
  change (x.val *ᵥ Pi.single j 1) i = _
  rw [mulVec_single]
  simp

theorem columns (test : ∀ j : I, x • axis K j = y • axis K j) : x = y := by
  apply Subtype.ext
  ext i j
  rw [←entry,←entry,test]

theorem action (ij : i ≠ j) (a : K) (v : I → K) :
    move K ij a • v = v + Pi.single i (a*v j) := by
  change transvection i j a *ᵥ v = _
  rw [transvection,add_mulVec,one_mulVec,single_mulVec]
  rfl

theorem scale (x : SpecialLinearGroup I K) (a : K) (v : I → K) :
    x • (a • v) = a • (x • v) := mulVec_smul _ _ _

theorem on_line (x : SpecialLinearGroup I K) (i : I) (a : K) :
    x • (Pi.single i a : I → K) = a • (x • axis K i) := by
  rw [←scale]
  congr 1
  funext j
  by_cases e : j = i
  · subst j
    simp [axis]
  simp [axis,e]

def Row (i : I) (x : SpecialLinearGroup I K) :=
  ∀ v : I → K, ∀ k, k ≠ i → (x • v) k = v k

theorem Row.hit (h : Row i x) (ij : i ≠ j) :
    x • axis K j = axis K j + Pi.single i (x.val i j) := by
  funext n
  by_cases e : n = i
  · subst n
    rw [entry,Pi.add_apply,Pi.single_eq_same]
    simp [axis,ij]
  rw [h _ _ e,Pi.add_apply,Pi.single_eq_of_ne e,add_zero]

end QIso.Special

