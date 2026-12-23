import Quasigroup.SignedJointSquare
import Quasigroup.SignedActive
import Quasigroup.SignedJoinedCut

/-! The retained product is covered by the original two regions. The
coordinate projections agree with their individual reduced actions. -/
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

abbrev Block (I K : Type*) := V I K × V I K

structure Duo (F : Component s I G) (form : Bool) (C : Set I)
    (F' : Component s' I' G) (form' : Bool) (C' : Set I') (H : Subgroup G) : Prop where
  left : Silent F (V I' K')
  right : Silent F' (V I K)
  cover : F.region form C ⊔ F'.region form' C' = H

namespace Duo
variable (t : Duo F form C F' form' C' H)
include t

theorem swap : Duo F' form' C' F form C H :=
  ⟨t.right,t.left,(sup_comm _ _).trans t.cover⟩

theorem sub : F.region form C ≤ H := le_sup_left.trans t.cover.le

theorem fixed (g : H) : OutsideFixed K C g.val :=
  (t.right.state (t.cover.ge g.property)).out

def moduleAction : DistribMulAction H (V C K) := reducedAction F t.fixed

theorem joint : Joint (Subgroup.inclusion t.sub) (Subgroup.inclusion t.swap.sub) := by
  have c : ∀ a ∈ F.region form C, ∀ b ∈ F'.region form' C', a*b = b*a :=
    fun _ m _ n => F.central (F.sub _ _ m) (t.right _ (F'.sub _ _ n))
  constructor
  · exact fun a b => Subtype.ext (c _ a.property _ b.property)
  intro g
  obtain ⟨⟨a,b⟩,e⟩ := combine_onto c ⟨g.val,t.cover.ge g.property⟩
  exact ⟨a,b,Subtype.ext e⟩

theorem compatible :
    letI := t.moduleAction
    letI := F.reduced form C
    Agrees (Subgroup.inclusion t.sub) (Block C K) := fun _ _ => rfl

theorem inactive :
    letI := t.moduleAction
    ∀ g : F'.region form' C', ∀ z : V C K, Subgroup.inclusion t.swap.sub g • z = z := by
  letI := t.moduleAction
  intro g z
  apply pad_inj K C
  refine (pad_act F t.fixed _ z).trans ?_
  exact DFunLike.congr_fun (t.right _ (F'.sub _ _ g.property)) _

theorem other :
    letI := t.moduleAction
    ∀ g : F'.region form' C', ∀ z : Block C K, Subgroup.inclusion t.swap.sub g • z = z :=
  fun g z => Prod.ext (t.inactive g z.1) (t.inactive g z.2)

end Duo

end QIso.Signed
