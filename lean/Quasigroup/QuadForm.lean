import Quasigroup.QuadExtend
import Quasigroup.Phase

/-! Represent a symmetric character-valued form by a symmetric form over a single cyclic ring. This also works when the modulus is composite. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]

abbrev ScalarForm (n : ℕ) (G : Type*) [AddCommGroup G] := G →+ G →+ ZMod n

structure Sym (n : ℕ) (G : Type*) [AddCommGroup G] where
  form : ScalarForm n G
  commute : ∀ x y, form x y = form y x

namespace Sym

variable (b : Sym n G)

def lift : Form G :=
  AddMonoidHom.mk' (fun x => (primitive n).compAddMonoidHom (b.form x)) (by
    intro x y
    ext a
    simp [AddChar.map_add_eq_mul])

omit [Fintype G] in
theorem lift_apply (x y : G) : b.lift x y = primitive n (b.form x y) := rfl

omit [Fintype G] in
theorem symmetric : b.lift = transpose b.lift := by
  ext x y
  rw [transpose_apply,lift_apply,lift_apply,b.commute]

variable (n : ℕ) [NeZero n] [Module (ZMod n) G] (B : Form G) (s : B = transpose B)

def scalar : Sym n G where
  form := AddMonoidHom.mk' (fun x => row n (B x)) (by
    intro x y
    ext t
    apply primitive_inj
    rw [AddMonoidHom.add_apply,AddChar.map_add_eq_mul,eval_row,eval_row,eval_row,
      map_add,AddChar.add_apply])
  commute x y := by
    change row n (B x) y = row n (B y) x
    apply primitive_inj
    rw [eval_row,eval_row]
    exact congrArg (fun F : Form G => F x y) s

omit [Fintype G] in
theorem scalar_lift : (scalar n B s).lift = B := by
  ext x y
  exact eval_row _ _
end Sym

end QIso.Fourier

