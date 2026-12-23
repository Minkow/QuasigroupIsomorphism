import Quasigroup.BlockRoots
import Quasigroup.DenseRectangle

/-! Each intersection with a root group costs at most the
ambient index. The three-root relation forces an entire
rectangle of allowable parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open BlockTest Module
universe u v w t
variable {K : Type u} [Field K] {I : Type v} {E : I → Type w}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    {G : Type t} [Group G] [DistribMulAction G (Blocks E)] {i j k : I}
    (R : Roots K E G) (P : Subgroup G)

def allowed (ij : i ≠ j) : AddSubgroup (E j →ₗ[K] E i) :=
  (P.comap (R.σ ij)).toAddSubgroup

theorem allowed_iff (ij : i ≠ j) (x : E j →ₗ[K] E i) :
    x ∈ allowed R P ij ↔ R.root i j ij x ∈ P := Iff.rfl

theorem index_allowed [Finite G] (ij : i ≠ j) : (allowed R P ij).index ≤ P.index := by
  rw [allowed,Subgroup.index_toAddSubgroup,Subgroup.index_comap]
  have h : P.relIndex (⊤ : Subgroup G) ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact Subgroup.index_ne_zero_of_finite
  exact (Subgroup.relIndex_le_of_le_right le_top h).trans_eq (Subgroup.relIndex_top_right _)

theorem product_allowed (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (x : E j →ₗ[K] E i) (hx : x ∈ allowed R P ij)
    (y : E k →ₗ[K] E j) (hy : y ∈ allowed R P jk) :
    x.comp y ∈ allowed R P ik := by
  rw [allowed_iff] at hx hy ⊢
  have t := P.mul_mem hx hy
  rw [R.product ij x jk ik y] at t
  exact (P.mul_mem_cancel_right hx).mp ((P.mul_mem_cancel_left hy).mp t)

variable [Finite G] [Finite K] [∀ i, FiniteDimensional K (E i)] {r : ℕ}
    (p : ℕ) [Fact p.Prime] [ch : CharP K p]
include ch

theorem room (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k)
    (pos : 0 < finrank K (E j))
    (cost : P.index ^ 2 < Nat.card K ^ (finrank K (E j) * (r+1))) :
    ∃ U : Submodule K (E i), ∃ W : Submodule K (E k),
      finrank K (E i) ≤ finrank K U + 2*r ∧ finrank K W ≤ 2*r ∧
      ∀ z : E k →ₗ[K] E i, (∀ d, z d ∈ U) → (∀ d ∈ W, z d = 0) → R.root i k ik z ∈ P := by
  rw [pow_two] at cost
  exact rectangle p _ _ _ (product_allowed R P ij jk ik) _ pos
    ((Nat.mul_le_mul (index_allowed R P ij) (index_allowed R P jk)).trans_lt cost)

end QIso.SmallIndex
