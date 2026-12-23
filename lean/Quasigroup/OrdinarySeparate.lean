import Quasigroup.OrdinaryPerfect

/-! Two independent slots. It suffices that one factor acts on one slot
with vanishing H⁰ and H¹ and fixes the other slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Ordinary
open Gluing Gluing.Patch BlockTest Tensor Separation
attribute [local instance] contra Tensor.diagonal
universe u v w t r i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]

variable {I : Type i} [DecidableEq I] [Finite I]
    {F : I → Type t} [∀ j, Group (F j)] {j k : I}
    {M : Type v} [AddCommGroup M] [DistribMulAction (∀ a, F a) M]
    {N : Type w} [AddCommGroup N] [DistribMulAction (∀ a, F a) N]


variable [Module (ZMod p) M] [Module (ZMod p) N]

omit [Finite I] in
theorem Fixed.tensor (A : Fixed F j M) (B : Fixed F j N) : Fixed F j (M ⊗[ZMod p] N) := by
  intro g v
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero]
  | add x y hx hy => rw [smul_add,hx,hy]
  | tmul x y => rw [Tensor.pure,A g x,B g y]

omit [Finite I] in
theorem Fixed.other [Finite M] (A : Fixed F j M) (B : At F j N) :
    At F j (M ⊗[ZMod p] N) := by
  letI := DistribMulAction.compHom M (inject F j)
  letI := DistribMulAction.compHom N (inject F j)
  have h : Active (F j) N := B
  exact h.rows (p := p) A

omit [Finite I] in
theorem At.other [Finite N] (A : At F j M) (B : Fixed F j N) :
    At F j (M ⊗[ZMod p] N) := by
  letI := DistribMulAction.compHom M (inject F j)
  letI := DistribMulAction.compHom N (inject F j)
  have h : Active (F j) M := A
  exact (h.rows (p := p) B).exchange

theorem separate [Finite N] (A : At F j M) (B : Fixed F j N) :
    HOneZero (∀ a, F a) (M ⊗[ZMod p] N) := (A.other B).product

theorem common (perf : ∀ i, Perfect (⊤ : Subgroup (F i)))
    (same : Local F j (M ⊗[ZMod p] N))
    (A : ∀ k, j ≠ k → Fixed F k M) (B : ∀ k, j ≠ k → Fixed F k N) :
    HOneZero (∀ a, F a) (M ⊗[ZMod p] N) :=
  same.product perf (fun k h => (A k h).tensor (B k h))

end QIso.Ordinary
