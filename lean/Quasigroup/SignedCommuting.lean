import Quasigroup.SignedOrdinary

/-! Two commuting homomorphic images suffice for descent. An active
first factor or a fixed perfect second factor forces the residual error to vanish. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Gluing Gluing.Patch Tensor Parabolic Ordinary Separation
attribute [local instance] Tensor.diagonal
universe u v w t l r m
variable {A : Type u} [Group A] {B : Type v} [Group B] {G : Type w} [Group G]
  {X : Type t} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type l} [AddCommGroup Y] [DistribMulAction G Y]
  {p : ℕ} [Fact p.Prime]
  {f : A →* G} {k : B →* G}

structure Joint (f : A →* G) (k : B →* G) : Prop where
  comm : ∀ a b, Commute (f a) (k b)
  onto : ∀ g : G, ∃ a b, f a * k b = g

theorem Joint.swap (h : Joint f k) : Joint k f where
  comm b a := (h.comm a b).symm
  onto g := by
    obtain ⟨a,b,rfl⟩ := h.onto g
    exact ⟨b,a,(h.comm a b).symm.eq⟩

def Agrees (f : A →* G) (X : Type t) [AddCommGroup X]
    [DistribMulAction G X] [DistribMulAction A X] :=
  ∀ a : A, ∀ x : X, f a • x = a • x

variable [DistribMulAction A X] (e : Agrees f X) (h : Joint f k)

include e in
theorem Agrees.origin (a : HOneZero A X) (P : Patch G X) :
    ∃ z : X, ∀ x, f x ∈ (P.changeOrigin z).homogeneous := by
  have law (x y : A) : P.error (f (x*y)) = P.error (f x) + x • P.error (f y) := by
    rw [map_mul,P.cocycle,e]
  obtain ⟨z,d⟩ := a (fromFunction (fun x => P.error (f x)) law)
  refine ⟨z,fun x => (P.changed_zero _ _).mpr ?_⟩
  rw [e]
  exact (fromFunction_value _ law x).symm.trans (d x)

include h e

theorem Joint.active (a : Active A X) : HOneZero G X := by
  intro P
  obtain ⟨z,t⟩ := e.origin a.h1 P
  refine ⟨z,fun g => (P.changed_zero _ _).mp ?_⟩
  obtain ⟨x,y,rfl⟩ := h.onto g
  refine (P.changeOrigin z).homogeneous.mul_mem (t x) ?_
  exact a.h0 _ (fun l => (e l _).symm.trans
    ((P.changeOrigin z).commute_fixed (t l) (h.comm l y)))

theorem Joint.fixed (a : HOneZero A X) (b : Perfect (⊤ : Subgroup B))
    (triv : ∀ y : B, ∀ z : X, k y • z = z) : HOneZero G X := by
  intro P
  obtain ⟨z,t⟩ := e.origin a P
  refine ⟨z,fun g => (P.changed_zero _ _).mp ?_⟩
  obtain ⟨x,y,rfl⟩ := h.onto g
  refine (P.changeOrigin z).homogeneous.mul_mem (t x) ?_
  letI := DistribMulAction.compHom X k
  exact (BlockTest.AllSections.onMap_error k (P.changeOrigin z) y).symm.trans
    (trivial_error (BlockTest.AllSections.onMap k (P.changeOrigin z)) b triv y)

end QIso.Signed
