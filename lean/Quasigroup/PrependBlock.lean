import Quasigroup.TailSystem

/-! Suppose the tail already contains simultaneous diagonal
lifts. One further upper block row suffices for the full flag. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

variable {X : Type t} [AddCommGroup X] {M : Type d} [AddCommGroup M] [DistribMulAction G M]

def join (T : V ≃+ V) (L : V →+ W) : W × V ≃+ W × V where
  toFun x := (x.1 - L x.2,T x.2)
  invFun y := (y.1 + L (T.symm y.2),T.symm y.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp
  map_add' := by
    rintro ⟨x,y⟩ ⟨z,t⟩
    simp only [map_add,Prod.mk_add_mk]
    congr 1
    abel

def prepend (e : W × V ≃+ X) (T : V ≃+ V) (L : V →+ W) : X ≃+ X :=
  e.symm.trans ((join T L).trans e)

theorem prepend_apply (e : W × V ≃+ X) (T : V ≃+ V) (L : V →+ W) (x : W) (y : V) :
    prepend e T L (e (x,y)) = e (x-L y,T y) := by
  rw [prepend,AddEquiv.trans_apply,e.symm_apply_apply]
  rfl

namespace System
variable [DistribMulAction G X] [Module (ZMod p) M] [Finite M]
    (S : System G X) (e : W × V ≃+ X) (T : V ≃+ V) (R : Row G V W M)

include R in
theorem prepend_row (act : ∀ (g : G) a b, g • e (a,b) = e (g • a,g • b))
    (ready : (S.tail e).realizes T) (good : AllSections.{u,d,d} p G M) :
    ∃ L : V →+ W, S.realizes (prepend e T L) := by
  obtain ⟨z,hz⟩ := (S.errors e T R ready).simultaneous (p := p) good
  refine ⟨R.eval z,fun g => ?_⟩
  obtain ⟨f,hf,a⟩ := hz g
  refine ⟨f,hf,?_⟩
  intro v
  obtain ⟨⟨x,y⟩,rfl⟩ := e.surjective v
  rw [act,prepend_apply,prepend_apply,a,smul_sub,map_sub,AddMonoidHom.sub_apply,R.acts]
  congr 2
  abel

end System
end QIso.FlagLift
