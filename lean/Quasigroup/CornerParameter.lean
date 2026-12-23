import Quasigroup.CornerTest
import Mathlib.Algebra.Group.Hom.End

/-! An elementary split for additive parameter groups. In the
order-three case the difference of the two actions is itself idempotent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
variable {M : Type*} [AddCommGroup M]
local notation "End" => AddMonoid.End
variable {L T : End M}

def ParameterLaw (L T : End M) : Prop :=
  (L = T ∧ Function.Surjective ⇑(L-1)) ∨
    (Commute L T ∧ (∀ x : M, x+x = 0) ∧ L*L = L+1 ∧ T*T = T+1)

namespace ParameterLaw

variable (h : ParameterLaw L T)
include h

theorem onto : Function.Surjective ⇑(L-1) := by
  rcases h with v|⟨_,_,e,_⟩
  · exact v.2
  have k : (L-1)*L = 1 := by rw [sub_mul,one_mul,e,add_sub_cancel_left]
  intro x
  exact ⟨L x,congrArg (fun f : End M => f x) k⟩

theorem split (x : M) : ∃ y z, L y = T y ∧ L (T z) = z ∧ y+z = x := by
  rcases h with v|⟨e,t,l,r⟩
  · exact ⟨x,0,by rw [v.1],by simp,add_zero _⟩
  have two (a : End M) : a+a = 0 := AddMonoidHom.ext fun x => t (a x)
  have same (a : End M) : -a = a := neg_eq_of_add_eq_zero_right (two a)
  have s : (L-T)*(L-T) = L-T := by
    rw [sub_eq_add_neg,same,add_mul,mul_add,mul_add,l,r,e.eq]
    have k := two (T*L)
    have f := two 1
    calc
      _ = L+T+(T*L+T*L)+(1+1) := by abel
      _ = L+T := by rw [k,f,add_zero,add_zero]
  have f : L*T*(L-T) = L-T := by
    rw [mul_sub,mul_assoc L T L,←e.eq,←mul_assoc,l,mul_assoc L T T,r,
      add_mul,one_mul,mul_add,mul_one,add_sub_add_left_eq_sub]
    rw [sub_eq_add_neg,same,sub_eq_add_neg,same,add_comm]
  refine ⟨x-(L-T) x,(L-T) x,?_,congrArg (fun a : End M => a x) f,sub_add_cancel ..⟩
  apply sub_eq_zero.mp
  change (L-T) (x-(L-T) x) = 0
  rw [map_sub,sub_eq_zero]
  exact congrArg (fun a : End M => a x) s.symm

end ParameterLaw

end QIso.Corners
