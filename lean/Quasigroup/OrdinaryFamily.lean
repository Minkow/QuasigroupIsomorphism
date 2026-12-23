import Quasigroup.OrdinarySeparate
import Quasigroup.OrdinaryCoordinates

/-! A family of split form groups and special linear groups. Only
restriction to the indicated factors is needed to check a slot. -/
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


structure Family (p : ℕ) (F : I → Type t) [∀ j, Group (F j)] where
  K : I → Type u
  L : I → Type r
  [fields : ∀ j, Field (K j)]
  [finite : ∀ j, Finite (K j)]
  [prime : ∀ j, CharP (K j) p]
  [sizes : ∀ j, Fintype (L j)]
  [decide : ∀ j, DecidableEq (L j)]
  [small : ∀ j, Finite (F j)]
  big : ∀ j, 9 ≤ Fintype.card (L j)
  coordinates : ∀ j, Coordinates (K j) (L j) (F j)

namespace Family
attribute [local instance] fields sizes decide
variable (D : Family p F)

def onFactor (j : I) (M : Type*) [AddCommGroup M] [DistribMulAction (∀ a, F a) M] :=
  letI := DistribMulAction.compHom M (inject F j)
  (D.coordinates j).allows p M

def supported (M : Type*) [AddCommGroup M] [DistribMulAction (∀ a, F a) M] :=
  (∀ j, Fixed F j M) ∨ ∃ j, D.onFactor j M ∧ ∀ k, j ≠ k → Fixed F k M

omit [Finite I] [DecidableEq I] [Fact p.Prime] in
include D in
theorem perfect (i : I) : Perfect (⊤ : Subgroup (F i)) :=
  (D.coordinates i).perfect (D.big i)

omit [Finite I] in
theorem active (h : D.onFactor j M) : At F j M := by
  letI := D.finite j
  letI := D.prime j
  letI := D.small j
  letI := DistribMulAction.compHom M (inject F j)
  exact (D.coordinates j).single (D.big j) (p := p) h

theorem vanish (h : D.supported M) : HOneZero (∀ a, F a) M := by
  rcases h with h|⟨j,h,_⟩
  · exact fixed_all D.perfect h
  exact (D.active h).product

variable [Module (ZMod p) M] [Module (ZMod p) N]

omit [Finite I] in
theorem local_tensor (h : D.onFactor j M) (k : D.onFactor j N) :
    Local F j (M ⊗[ZMod p] N) := by
  letI := D.finite j
  letI := D.prime j
  letI := D.small j
  letI := DistribMulAction.compHom M (inject F j)
  letI := DistribMulAction.compHom N (inject F j)
  exact (D.coordinates j).tensor (D.big j) (p := p) h k

theorem tensor [Finite M] [Finite N] (h : D.supported M) (k : D.supported N) :
    HOneZero (∀ a, F a) (M ⊗[ZMod p] N) := by
  rcases h with h|⟨i,h,f⟩ <;> rcases k with k|⟨j,k,g⟩
  · exact fixed_all D.perfect (fun i => (h i).tensor (k i))
  · exact ((h j).other (D.active k)).product
  · exact separate (D.active h) (k i)
  rcases eq_or_ne j i with rfl|ne
  · exact common D.perfect (D.local_tensor h k) f g
  exact separate (D.active h) (g _ ne)

end Family
end QIso.Ordinary
