import Quasigroup.BlockFilter

/-! If the shear fixes the projected space pointwise, the
restriction of the normalized cocycle is additive. One more
application of the same two polynomials then gives its support. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Moving Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V] (P : Patch G V)

open BlockTest
variable {X : Type w} [AddCommGroup X] {a b : Shape} {A B : AddMonoid.End X}
    {s t : G} {σ : Multiplicative X →* G}

structure Shear (σ : Multiplicative X →* G) (a b : Shape) (s t : G) where
  A : AddMonoid.End X
  B : AddMonoid.End X
  left : a.forward A = 0
  right : b.forward B = 0
  first : ∀ x, σ (.ofAdd (A x))*s = s*σ (.ofAdd x)
  second : ∀ x, σ (.ofAdd (B x))*t = t*σ (.ofAdd x)

namespace Shear

def fixed (σ : Multiplicative X →* G) (V : Type*) [AddCommGroup V]
    [DistribMulAction G V] : AddSubgroup V where
  carrier := {v | ∀ x : X, σ (.ofAdd x) • v = v}
  zero_mem' _ := smul_zero _
  add_mem' := by
    intro v w hv hw x
    rw [smul_add,hv x,hw x]
  neg_mem' := by
    intro v hv x
    rw [smul_neg,hv x]

theorem stable (x : X) (v : V) (h : v ∈ fixed σ V) : σ (.ofAdd x) • v ∈ fixed σ V := by
  rw [show σ (.ofAdd x) • v = v from h x]
  exact h

def read (σ : Multiplicative X →* G) (x : X) := P.error (σ (.ofAdd x))

variable (R : Shear σ a b s t) (hs : P.error s = 0) (ht : P.error t = 0)
    [vec : Module (ZMod p) V] [Finite V] [src : Module (ZMod p) X]
    (fix : ∀ v : V, project a s V (project b t V v) ∈ fixed σ V)

include R hs ht vec src fix

theorem image (x : X) : read P σ x ∈ fixed σ V :=
  P.shear_filter (p := p) hs ht R.first R.second R.left R.right (fixed σ V) stable fix x

theorem additive (x y : X) : read P σ (x+y) = read P σ x + read P σ y := by
  have h := image (p := p) P R hs ht fix y
  unfold read
  rw [ofAdd_add,map_mul,P.cocycle,show σ (.ofAdd x) • P.error (σ (.ofAdd y)) = _ from h x]
  rfl

theorem support (x : X) :
    project a s V (project b t V (read P σ x)) = read P σ x :=
  two_filters (f := AddMonoidHom.id V) (D := read P σ)
    (P.shear_action hs R.first) (P.shear_action ht R.second)
    R.left R.right (additive (p := p) P R hs ht fix) x

omit fix in
theorem kill (zero : ∀ v : V, project a s V (project b t V v) = 0) (x : X) :
    read P σ x = 0 := by
  have h (v : V) : project a s V (project b t V v) ∈ fixed σ V := by
    rw [zero]
    exact AddSubgroup.zero_mem _
  exact (support (p := p) P R hs ht h x).symm.trans (zero _)

end Shear
end QIso.Gluing.Patch
