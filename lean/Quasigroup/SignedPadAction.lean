import Quasigroup.SignedPadForm

/-! For a subgroup fixing the omitted pairs the retained coordinates
carry an honest action, transported by zero extension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {C J B : Set I} {form : Bool}

variable {z v w : V I K}

variable (F : Component s I G) (fix : ∀ g : H, OutsideFixed K C g.val)
include F fix

theorem pad_return (g : H) (v : V C K) :
    pad K C (crop K C (g.val • pad K C v)) = g.val • pad K C v := by
  rw [pad_crop]
  exact mask_id ⟨_,(F.iso _).inside (fix g) (pad_band v)⟩

def reducedAction : DistribMulAction H (V C K) where
  smul g v := crop K C (g.val • pad K C v)
  one_smul v := by
    change crop K C ((1 : G) • pad K C v) = v
    rw [one_smul,crop_pad]
  mul_smul a b v := by
    change crop K C ((a.val*b.val) • pad K C v) =
      crop K C (a.val • pad K C (crop K C (b.val • pad K C v)))
    rw [mul_smul,pad_return F fix]
  smul_zero g := by
    change crop K C (g.val • pad K C 0) = _
    rw [map_zero,smul_zero,map_zero]
  smul_add g v w := by
    change crop K C (g.val • pad K C (v+w)) =
      crop K C (g.val • pad K C v) + crop K C (g.val • pad K C w)
    rw [map_add,smul_add,map_add]

theorem pad_act (g : H) (v : V C K) :
    letI := reducedAction F fix
    pad K C (g • v) = g.val • pad K C v := pad_return F fix g v

theorem pad_isometry (g : H) : letI := reducedAction F fix
    Isometry s C g := by
  letI := reducedAction F fix
  intro x y
  rw [←pad_form,pad_act F fix,pad_act F fix,F.iso,pad_form]

end QIso.Signed
