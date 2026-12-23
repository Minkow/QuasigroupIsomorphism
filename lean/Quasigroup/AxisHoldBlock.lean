import Quasigroup.AxisFrameSends
import Quasigroup.AxisFrameCompose
import Quasigroup.BlockCommutator
import Quasigroup.LinearSupport

/-! Express the subgroup supplied by the small-index theorem as the insertion along one split frame. The other summand has dimension exactly the stated support loss. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

variable {P : Subgroup (SpecialLinearGroup N K)} (B : Block P)

def main : Split K B.M N where
  pair := (B.e.toLinearMap.comp (LinearMap.inl K _ _),
    (LinearMap.fst K _ _).comp B.e.symm.toLinearMap)
  valid := by
    apply LinearMap.ext
    intro v
    change (B.e.symm (B.e (v,0))).1 = v
    rw [B.e.symm_apply_apply]

def tail : Split K (Fin B.s) N where
  pair := (B.e.toLinearMap.comp (LinearMap.inr K _ _),
    (LinearMap.snd K _ _).comp B.e.symm.toLinearMap)
  valid := by
    apply LinearMap.ext
    intro v
    change (B.e.symm (B.e (0,v))).2 = v
    rw [B.e.symm_apply_apply]

theorem read (x y) : (main B).right (B.e (x,y)) = x := by
  change (B.e.symm (B.e (x,y))).1 = x
  rw [B.e.symm_apply_apply]

theorem inside (x : SpecialLinearGroup B.M K) : (main B).push x ∈ P := by
  have e : (main B).push x = B.includeOne x := by
    apply B.same
    intro u v
    rw [Split.apply_push,read,B.include_act]
    change B.e (u,v) + B.e (_,0) = _
    rw [←map_add,Prod.mk_add_mk,add_zero,LinearMap.id_apply,add_sub_cancel]
  exact e ▸ B.include_mem x

def A := LinearMap.range (tail B).left
def C := LinearMap.range (main B).left

end QIso.AxisHold

