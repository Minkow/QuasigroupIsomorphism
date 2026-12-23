import Quasigroup.SignedDuoSquare

/-! The doubled carrier used for the protected forms also supplies
the equivariant quotient map used by the tests of the tensor section. -/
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


open Gluing Gluing.Patch
attribute [local instance] Tensor.diagonal
variable {K' : Type t} [Field K'] {I' : Type j} [Fintype I'] [DecidableEq I']
  [DistribMulAction G (V I' K')] {s' : Shape K'}
  {F : Component s I G} {C : Set I} {form : Bool} {H : Subgroup G}
  {F' : Component s' I' G} {form' : Bool} {C' : Set I'}

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) K] [Module (ZMod p) K']
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 600000

def Chart.onActive {W : Type l} [AddCommGroup W] [Module (ZMod p) W]
    [DistribMulAction H W] (F : Component s I G)
    (fix : ∀ g : H, OutsideFixed K C g.val)
    (q : W →+ V C K) (onto : Function.Surjective q)
    (eq : letI := reducedAction F fix
          ∀ g : H, ∀ z : W, q (g • z) = g • q z) :
    Chart (action p H W) K (whole C pos) where
  proj := (toBand K C).toAddMonoidHom.comp q
  onto := (toBand K C).surjective.comp onto
  law g z := by
    letI := reducedAction F fix
    change pad K C (q (g • z)) = g.val • pad K C (q z)
    rw [eq,pad_act F fix]

def Component.chart (F : Component s I G) (form : Bool) (C : Set I) :
    letI := F.reduced form C
    Chart (action p (F.region form C) (Block C K)) K (whole C pos) := by
  letI := F.reduced form C
  exact Chart.onActive F (F.off form C) (AddMonoidHom.fst _ _)
    (fun x => ⟨(x,0),rfl⟩) (fun _ _ => rfl)

namespace Duo
variable (t : Duo F form C F' form' C' H)

def firstChart :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    Chart (action p H (Block C K × Block C' K')) K (whole C pos) := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  exact Chart.onActive F t.fixed ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))
    (fun x => ⟨((x,0),0),rfl⟩) (fun _ _ => rfl)

def secondChart :
    letI := t.moduleAction
    letI := t.swap.moduleAction
    Chart (action p H (Block C K × Block C' K')) K' (whole C' pos) := by
  letI := t.moduleAction
  letI := t.swap.moduleAction
  exact Chart.onActive F' t.swap.fixed ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    (fun x => ⟨(0,(x,0)),rfl⟩) (fun _ _ => rfl)

end Duo

end QIso.Signed
