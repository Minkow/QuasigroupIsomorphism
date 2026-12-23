import Quasigroup.DetectionFormula

/-! An integral combination of three group actions deletes the cubic
term, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {E : Type j} [Ring E] {Z : Type l} [Ring Z]

namespace Slides
variable (L : Slides A B E) (C : E →+ E →+ Z) {a : A} {b : B} {u v s t : E}

theorem cancel {U V S T : Z} (test : L.Test a b u v s t)
    (x : Pre C u U) (y : Pre C v V) (z : Pre C s S) (w : Pre C t T) :
    C L.i L.j * (U-1) * (V-1) * (1+S-T) = L.formula C s t a b := by
  unfold Pre at z w
  have kill : C (L.h a b * t) (L.e b) =
      C (L.h a b) (L.e b) + C (L.h a b * s) (L.e b) := by
    rw [test.moment,map_add,AddMonoidHom.add_apply]
  rw [L.raw C test x y, formula_eq,value,mul_sub,mul_add,mul_one]
  simp only [add_mul,z,w,test.ds,test.dt,test.es,test.et,kill]
  abel

structure Covariant (g : E) (a a' : A) (b b' : B) (s t : E) : Prop where
  fix : L.j*g = L.j
  left : L.d a'*g = L.d a
  right : L.e b'*g = L.e b
  twice : L.h a' b'*g = L.h a b
  aux₁ : Commute s g
  aux₂ : Commute t g

theorem invariant {g : E} {a' : A} {b' : B} {W : Z}
    (cov : L.Covariant g a a' b b' s t) (pre : Pre C g W) :
    L.formula C s t a' b' * W = L.formula C s t a b := by
  unfold Pre at pre
  have swap (x y : E) (k : Commute y g) : x*y*g = x*g*y := by
    rw [mul_assoc,k.eq,←mul_assoc]
  simp only [formula_eq,value,sub_mul,add_mul,pre,
    swap _ _ cov.aux₁,swap _ _ cov.aux₂,cov.fix,cov.left,cov.right,cov.twice]

theorem Covariant.prod {L : Slides A B E} {N : Slides A B Z} {g : E} {w s' t' : Z}
    {a' : A} {b' : B} (l : L.Covariant g a a' b b' s t)
    (n : N.Covariant w a a' b b' s' t') :
    (L.product N).Covariant (g,w) a a' b b' (s,s') (t,t') :=
  ⟨Prod.ext l.fix n.fix, Prod.ext l.left n.left, Prod.ext l.right n.right,
    Prod.ext l.twice n.twice, Prod.ext l.aux₁.eq n.aux₁.eq, Prod.ext l.aux₂.eq n.aux₂.eq⟩


end Slides

end QIso.Detection
