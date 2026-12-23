import Quasigroup.MultipleLifts
import Quasigroup.RowTensor

/-! Keep the group label when projecting away the first block.
Different labels may induce the same transformation on the tail. -/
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

structure System (G X : Type*) [Group G] [AddCommGroup X] where
  has : G → AddMonoid.End X → Prop
  one : has 1 1
  mult : ∀ {g h f k}, has g f → has h k → has (g*h) (f*k)

def System.ofGroup (G : Type*) [Group G] (H : Subgroup (AddMonoid.End X)ˣ) : System G X where
  has _ f := ∃ x ∈ H, x.val = f
  one := ⟨_,H.one_mem,rfl⟩
  mult := by
    rintro _ _ _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,H.mul_mem h k,rfl⟩

namespace System
variable (S : System G X) (e : W × V ≃+ X)

def tail : System G V where
  has g k := ∃ f, S.has g f ∧ ∃ z : V →+ W,
    ∀ a b, f (e (a,b)) = e (g • a + z b,k b)
  one := ⟨1,S.one,0,fun a b => by rw [one_smul,AddMonoidHom.zero_apply,add_zero]; rfl⟩
  mult := by
    rintro g h k l ⟨f,hf,u,a⟩ ⟨f',hf',v,b⟩
    refine ⟨_,S.mult hf hf',(linear W g).comp v + u.comp l,?_⟩
    intro x y
    change f (f' (e (x,y))) = e ((g*h) • x + (g • v y + u (l y)),k (l y))
    rw [b,a,smul_add,mul_smul,add_assoc]

def realizes (S : System G X) [DistribMulAction G X] (T : X ≃+ X) :=
  ∀ g, ∃ f, S.has g f ∧ ∀ x, f (T x) = T (g • x)

variable (T : V ≃+ V) (R : Row G V W M)

def errors (ready : (S.tail e).realizes T) : Errors G M where
  has g z := ∃ f, S.has g f ∧ ∀ a b, f (e (a,T b)) = e (g • a + R.eval z (g • b),T (g • b))
  one := ⟨1,S.one,fun a b => by
    rw [one_smul,one_smul,map_zero,AddMonoidHom.zero_apply,add_zero]
    rfl⟩
  total := by
    intro g
    obtain ⟨k,⟨f,hf,u,a⟩,b⟩ := ready g
    obtain ⟨z,hz⟩ := R.onto ((u.comp T.toAddMonoidHom).comp (linear V g⁻¹))
    refine ⟨z,f,hf,?_⟩
    intro x y
    rw [a,b,hz]
    change e (g • x + u (T y),_) = e (g • x + u (T (g⁻¹ • g • y)),_)
    rw [inv_smul_smul]
  mult := by
    rintro g h z t ⟨f,hf,a⟩ ⟨k,hk,b⟩
    refine ⟨_,S.mult hf hk,?_⟩
    intro x y
    change f (k (e (x,T y))) = _
    rw [b,a,smul_add,mul_smul,mul_smul,map_add,AddMonoidHom.add_apply,R.acts]
    congr 2
    abel

end System
end QIso.FlagLift
