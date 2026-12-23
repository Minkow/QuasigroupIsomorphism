import Quasigroup.SimpleSource

/-! Intrinsic permutation of the simple positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Diagonal
open Subgroup Finset Equiv
universe u v w
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {S : Type w} [Group S] [IsSimpleGroup S]

namespace Positions
variable [Fintype I] [∀ i, IsSimpleGroup (T i)]
    (nonab : ∀ i, Nonabelian (T i))

def dest (f : MulAut (∀ i, T i)) (i : I) :=
  (simple_source ((Pi.evalMonoidHom T i).comp f.symm.toMonoidHom)
    ((eval_surj T i).comp f.symm.surjective) (nonab i)).choose

theorem backwards (f : MulAut (∀ i, T i)) (i : I) (x : ∀ i, T i) :
    f.symm x i = 1 ↔ x (dest nonab f i) = 1 :=
  (simple_source ((Pi.evalMonoidHom T i).comp f.symm.toMonoidHom)
    ((eval_surj T i).comp f.symm.surjective) (nonab i)).choose_spec x

theorem tracks (f : MulAut (∀ i, T i)) (i : I) (x : ∀ i, T i) :
    f x (dest nonab f i) = 1 ↔ x i = 1 := by
  rw [← backwards,f.symm_apply_apply]

theorem one (i : I) : dest nonab 1 i = i :=
  identify_source (T := T) (fun x => (backwards nonab 1 i x).symm)

theorem mul (g f : MulAut (∀ i, T i)) (i : I) :
    dest nonab (g*f) i = dest nonab g (dest nonab f i) := by
  refine identify_source (T := T) fun x => ?_
  rw [← backwards,← backwards,← backwards]
  rfl

def action : MulAut (∀ i, T i) →* Perm I where
  toFun f := {
    toFun := dest nonab f
    invFun := dest nonab f⁻¹
    left_inv i := by rw [← mul,inv_mul_cancel,one]
    right_inv i := by rw [← mul,mul_inv_cancel,one]
  }
  map_one' := Equiv.ext (one nonab)
  map_mul' g f := Equiv.ext (mul nonab g f)

theorem inner (z : ∀ i, T i) : action nonab (MulAut.conj z) = 1 := by
  apply Equiv.ext
  intro i
  change dest nonab (MulAut.conj z) i = i
  refine identify_source (T := T) (fun x => ?_)
  rw [← backwards]
  change (MulAut.conj z)⁻¹ x i = 1 ↔ _
  rw [← map_inv,MulAut.conj_apply,Pi.mul_apply,Pi.mul_apply,Pi.inv_apply]
  exact (MulAut.conj (z⁻¹ i)).map_eq_one_iff

end Positions
end QIso.Diagonal
