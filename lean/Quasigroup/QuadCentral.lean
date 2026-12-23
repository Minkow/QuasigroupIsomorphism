import Quasigroup.QuadForm

/-! A finite abelian extension whose characters integrating the central coordinate give precisely the desired polarizations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Sym
variable (b : Sym n G)

@[ext] structure Central (b : Sym n G) where
  x : G
  t : ZMod n

def split : b.Central ≃ G × ZMod n where
  toFun u := (u.x,u.t)
  invFun z := ⟨z.1,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype b.Central := Fintype.ofEquiv _ b.split.symm

instance : Zero b.Central where
  zero := ⟨0,0⟩
instance : Add b.Central where
  add u v := ⟨u.x+v.x,u.t+v.t-b.form u.x v.x⟩
instance : Neg b.Central where
  neg u := ⟨-u.x,-u.t-b.form u.x u.x⟩
instance : AddCommGroup b.Central where
  add_assoc u v w := by
    apply Central.ext
    · exact add_assoc _ _ _
    change u.t+v.t-b.form u.x v.x+w.t-b.form (u.x+v.x) w.x =
      u.t+(v.t+w.t-b.form v.x w.x)-b.form u.x (v.x+w.x)
    rw [map_add,AddMonoidHom.add_apply,map_add]
    abel
  zero_add u := by
    apply Central.ext
    · exact zero_add _
    change 0+u.t-b.form 0 u.x = _
    simp
  add_zero u := by
    apply Central.ext
    · exact add_zero _
    change u.t+0-b.form u.x 0 = _
    simp
  neg_add_cancel u := by
    apply Central.ext
    · exact neg_add_cancel _
    change -u.t-b.form u.x u.x+u.t-b.form (-u.x) u.x = 0
    rw [map_neg,AddMonoidHom.neg_apply]
    abel
  add_comm u v := by
    apply Central.ext
    · exact add_comm _ _
    change u.t+v.t-b.form u.x v.x = v.t+u.t-b.form v.x u.x
    rw [add_comm,b.commute]
  nsmul := nsmulRec
  zsmul := zsmulRec

def center : ZMod n →+ b.Central where
  toFun t := ⟨0,t⟩
  map_zero' := rfl
  map_add' u v := by
    apply Central.ext
    · exact (zero_add _).symm
    change u+v = u+v-b.form 0 0
    simp

omit [Fintype G] [NeZero n] in
theorem center_injective : Function.Injective b.center :=
  fun _ _ e => congrArg Central.t e

def sectionAt (x : G) : b.Central := ⟨x,0⟩

omit [Fintype G] [NeZero n] in
theorem equation (x y : G) :
    b.sectionAt (x+y) = b.sectionAt x + b.sectionAt y + b.center (b.form x y) := by
  apply Central.ext
  · exact (add_zero _).symm
  change 0 = 0+0-b.form x y+b.form x y-b.form (x+y) 0
  simp

end Sym

end QIso.Fourier

