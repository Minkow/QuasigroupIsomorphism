import Quasigroup.DetectionPass

/-! The required conditions on each original slot are identities in an
endomorphism ring. They can be checked separately before taking the product. -/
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

structure Slides (A B E : Type*) [AddCommGroup A] [AddCommGroup B] [Ring E] where
  i : E
  j : E
  d : A →+ E
  e : B →+ E
  h : A →+ B →+ E

namespace Slides
variable (L : Slides A B E)

structure Test (a : A) (b : B) (u v s t : E) : Prop where
  from_u : L.i*u = L.i + L.d a
  fixes_j : L.j*u = L.j
  fixes_i : L.i*v = L.i
  from_v : L.j*v = L.j + L.e b
  twice : L.d a*v = L.d a + L.h a b
  ds : L.d a*s = L.d a
  dt : L.d a*t = L.d a
  es : L.e b*s = L.e b
  et : L.e b*t = L.e b
  moment : L.h a b*t = L.h a b + L.h a b*s

def product (N : Slides A B Z) : Slides A B (E × Z) where
  i := (L.i,N.i)
  j := (L.j,N.j)
  d := L.d.prod N.d
  e := L.e.prod N.e
  h := AddMonoidHom.mk' (fun a => (L.h a).prod (N.h a)) (by
    intro x y
    apply AddMonoidHom.ext
    intro b
    exact Prod.ext (DFunLike.congr_fun (map_add L.h x y) b)
      (DFunLike.congr_fun (map_add N.h x y) b))

theorem Test.prod {L : Slides A B E} {N : Slides A B Z} {a : A} {b : B} {u v s t : E}
    {u' v' s' t' : Z} (l : L.Test a b u v s t) (n : N.Test a b u' v' s' t') :
    (L.product N).Test a b (u,u') (v,v') (s,s') (t,t') :=
  ⟨Prod.ext l.from_u n.from_u,Prod.ext l.fixes_j n.fixes_j,Prod.ext l.fixes_i n.fixes_i,
    Prod.ext l.from_v n.from_v,Prod.ext l.twice n.twice,Prod.ext l.ds n.ds,Prod.ext l.dt n.dt,
    Prod.ext l.es n.es,Prod.ext l.et n.et,Prod.ext l.moment n.moment⟩

end Slides

end QIso.Detection
