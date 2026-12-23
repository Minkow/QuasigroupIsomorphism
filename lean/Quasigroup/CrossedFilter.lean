import Quasigroup.BlockFilter
import Quasigroup.TensorAction

/-! On mixed-support pure tensors, the two projections act on
different factors. The argument does not split either tensor
factor into irreducibles. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Tensor
attribute [local instance] diagonal
universe u v w i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]
    {x : V} {y : W} {s t : G} {a b : Shape}

theorem fix_tmul (hx : s • x = x) (hy : s • y = y) :
    s • (x ⊗ₜ[ZMod p] y) = x ⊗ₜ[ZMod p] y := by rw [Tensor.pure,hx,hy]

theorem fix_first (a : Shape) (hx : s • x = x) (y : W) :
    project a s _ (x ⊗ₜ[ZMod p] y) = x ⊗ₜ[ZMod p] project a s W y := by
  let f := (TensorProduct.mk (ZMod p) V W x).toAddMonoidHom
  refine (pass a (s := s) (x := y) f ?_).symm
  intro n
  change x ⊗ₜ[ZMod p] (s^n • y) = s^n • (x ⊗ₜ[ZMod p] y)
  rw [Tensor.pure,act_fixed hx]

theorem fix_second (a : Shape) (hy : s • y = y) (x : V) :
    project a s _ (x ⊗ₜ[ZMod p] y) = project a s V x ⊗ₜ[ZMod p] y := by
  let f := ((TensorProduct.mk (ZMod p) V W).flip y).toAddMonoidHom
  refine (pass a (s := s) (x := x) f ?_).symm
  intro n
  change (s^n • x) ⊗ₜ[ZMod p] y = s^n • (x ⊗ₜ[ZMod p] y)
  rw [Tensor.pure,act_fixed hy]

def DisjointOn (s t : G) (V : Type*) [AddCommGroup V] [DistribMulAction G V] :=
  ∀ v : V, ∃ x y : V, s • x = x ∧ t • y = y ∧ v = x+y

def pairs (a b : Shape) (s t : G) (V W : Type*) [AddCommGroup V] [DistribMulAction G V]
    [AddCommGroup W] [DistribMulAction G W] (p : ℕ)
    [Module (ZMod p) V] [Module (ZMod p) W] : AddMonoid.End (V ⊗[ZMod p] W) :=
  project a s _ * project b t _

theorem crossed (comm : Commute s t) (h : DisjointOn s t V) (k : DisjointOn s t W)
    (a b : Shape) (x : V) (y : W) :
    pairs a b s t V W p (x ⊗ₜ[ZMod p] y) =
        (project a s V x ⊗ₜ[ZMod p] project b t W y) +
        (project b t V x ⊗ₜ[ZMod p] project a s W y) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h x
  obtain ⟨r,q,hr,hq,rfl⟩ := k y
  have l : pairs a b s t V W p (u ⊗ₜ[ZMod p] r) = 0 :=
    both_drop a b comm (fix_tmul hu hr)
  have m : pairs a b s t V W p (v ⊗ₜ[ZMod p] q) = 0 := by
    change project a s _ (project b t _ _) = _
    rw [drop b (fix_tmul hv hq),map_zero]
  have n : pairs a b s t V W p (v ⊗ₜ[ZMod p] r) =
      project a s V v ⊗ₜ[ZMod p] project b t W r := by
    change project a s _ (project b t _ _) = _
    rw [fix_first b hv,fix_second a (unchanged b comm hr)]
  have o : pairs a b s t V W p (u ⊗ₜ[ZMod p] q) =
      project b t V u ⊗ₜ[ZMod p] project a s W q := by
    change project a s _ (project b t _ _) = _
    rw [fix_second b hq,fix_first a (unchanged b comm hu)]
  rw [TensorProduct.add_tmul,TensorProduct.tmul_add,TensorProduct.tmul_add]
  simp only [map_add,l,m,n,o,drop a hu,drop a hr,drop b hv,drop b hq,zero_add,add_zero]
  exact add_comm _ _

end QIso.BlockTest
