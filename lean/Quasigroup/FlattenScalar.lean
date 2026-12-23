import Quasigroup.CatalogComplete

/-! A cyclic quadratic coordinate, with no restriction on the characteristic. Its defect is additive in both variables by symmetry. In particular the constant at zero is forced. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Flatten
open Plot Finset Fourier.Predictor
universe u v w a b c i j
variable {s t s' t' : Shape.{u}} {B C : Block.{u}} {Z : Type v}
  {X : Type a} {Y : Type b} {U : Type c} {V : Type w}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup U] [AddCommGroup V]
  {m n k r : ℕ}

structure Scalar (X : Type a) [AddCommGroup X] (n : ℕ) where
  value : X → ZMod n
  law : ∀ x y z, defect value (x+y) z = defect value x z + defect value y z

namespace Scalar

theorem ext {q r : Scalar X n} (h : ∀ x, q.value x = r.value x) : q = r := by
  cases q
  cases r
  congr 1
  exact funext h

theorem swap (q : Scalar X n) (x y : X) :
    defect q.value x y = defect q.value y x := by
  unfold defect
  rw [add_comm x y]
  abel

theorem second (q : Scalar X n) (x y z : X) :
    defect q.value x (y+z) = defect q.value x y + defect q.value x z := by
  rw [q.swap,q.law,q.swap y x,q.swap z x]

def polar (q : Scalar X n) : X →+ (X →+ ZMod n) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (defect q.value x) (q.second x))
    (by intro x y; exact AddMonoidHom.ext (q.law x y))

theorem expand (q : Scalar X n) (x y : X) :
    q.value (x+y) = q.value x + q.value y + q.polar x y := by
  change _ = _ + (q.value (x+y) - q.value x - q.value y)
  abel

@[simp] theorem at_zero (q : Scalar X n) : q.value 0 = 0 := by
  have h := q.expand 0 0
  rw [zero_add,map_zero,add_zero] at h
  exact (add_eq_left.mp h.symm)

def pull (q : Scalar X n) (a : Y →+ X) : Scalar Y n where
  value := q.value ∘ a
  law x y z := by
    have h (x y) : defect (q.value ∘ a) x y = defect q.value (a x) (a y) := by
      simp only [defect,Function.comp_apply,map_add]
    rw [h,h,h,map_add,q.law]

theorem pulled (q : Scalar X n) (a : Y →+ X) (x y : Y) :
    (q.pull a).polar x y = q.polar (a x) (a y) := by
  change q.value (a (x+y)) - q.value (a x) - q.value (a y) =
    q.value (a x+a y) - q.value (a x) - q.value (a y)
  rw [map_add]

end Scalar

end QIso.Flatten

