import Quasigroup.IntertwinerAnswer
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! Construct the involution from a nondegenerate symmetric bilinear
form. No assumption on the characteristic or on alternation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap
universe u v w
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ι : Type w}

structure Pairing (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  form : LinearMap.BilinForm k V
  reg : form.Nondegenerate
  sym : form.IsSymm

namespace Pairing
variable (J : Pairing k V)

def dagger (a : End k V) := J.form.leftAdjointOfNondegenerate J.reg a

theorem law (a : End k V) (x y : V) :
    J.form (J.dagger a x) y = J.form x (a y) :=
  J.form.isAdjointPairLeftAdjointOfNondegenerate J.reg a x y

theorem unique (a b : End k V) (h : ∀ x y, J.form (b x) y = J.form x (a y)) :
    b = J.dagger a :=
  (J.form.isAdjointPair_iff_eq_of_nondegenerate J.reg b a).mp h

theorem twice (a : End k V) : J.dagger (J.dagger a) = a := by
  symm
  apply J.unique
  intro x y
  rw [J.sym.eq x (J.dagger a y),J.law,J.sym.eq]

def adjoint : StarRing (End k V) where
  star := J.dagger
  star_involutive := J.twice
  star_mul a b := by
    symm
    apply J.unique
    intro x y
    change J.form (J.dagger b (J.dagger a x)) y = J.form x (a (b y))
    rw [J.law,J.law]
  star_add a b := by
    symm
    apply J.unique
    intro x y
    change J.form (J.dagger a x + J.dagger b x) y = J.form x (a y + b y)
    rw [map_add,LinearMap.add_apply,J.law,J.law,map_add]

def keeps (g : (End k V)ˣ) := ∀ x y, J.form (g.val x) (g.val y) = J.form x y

theorem norm_test (g : (End k V)ˣ) :
    letI := J.adjoint
    J.keeps g ↔ norm g = 1 := by
  letI := J.adjoint
  have eq (x y : V) : J.form (norm g x) y = J.form (g.val x) (g.val y) :=
    J.law g.val (g.val x) y
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply sub_eq_zero.mp
    apply J.reg
    intro y
    rw [map_sub,LinearMap.sub_apply,eq,h,End.one_apply,sub_self]
  intro h x y
  rw [← eq,h,End.one_apply]

end Pairing
end QIso.Congruence
