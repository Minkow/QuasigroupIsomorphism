import Quasigroup.SliceKernel
import Quasigroup.ProductQuotient

/-! An explicit endpoint for all the discarded layers, including
the small central quotients. The number of derived steps is
logarithmic in the sum of the local class bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {ι : Type w} {C : ι → Type v} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {P : ι → Subgroup G}

theorem derived_mono (a : H ≤ K) (i : ℕ) : derived H i ≤ derived K i := by
  induction i with
  | zero => exact a
  | succ i ih => exact commutator_mono ih ih

theorem shift (H : Subgroup G) (i : ℕ) :
    derived H (i+1) = derived ⁅H,H⁆ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ⁅derived H (i+1),derived H (i+1)⁆ = ⁅derived ⁅H,H⁆ i,derived ⁅H,H⁆ i⁆
    rw [ih]

structure Bounds (π : G →* ∀ i, C i) (P U : ι → Subgroup G) (c : ι → ℕ)
    : Prop extends Slices π P where
  stable : ∀ i, (U i).Normal
  lower : ∀ i, U i ≤ P i ⊓ π.ker
  classes : ∀ i, ClassLE (U i) (c i)
  small : ∀ i, letI := stable i
    Nat.card ((P i ⊓ π.ker).map (QuotientGroup.mk' (U i))) ≤ 2

namespace Bounds
variable {U : ι → Subgroup G} {c : ι → ℕ}
    (b : Bounds π P U c) [Fintype ι]

include b

theorem inside : Finset.univ.sup U ≤ Finset.univ.sup P ⊓ π.ker := by
  rw [b.split]
  exact Finset.sup_le fun i m => (b.lower i).trans (Finset.le_sup (f := fun j => P j ⊓ π.ker) m)

variable [Finite G]

theorem central :
    ⁅Finset.univ.sup P ⊓ π.ker,(⊤ : Subgroup G)⁆ ≤ Finset.univ.sup U := by
  rw [b.split]
  haveI := Separation.join_normal b.stable Finset.univ
  apply join_central
  intro i
  haveI := b.normal i
  haveI := b.stable i
  exact (small_above _ _ (b.small i)).trans (Finset.le_sup (Finset.mem_univ _))

theorem last {t : ℕ} (h : ∑ i, c i < 2^t) :
    derived (Finset.univ.sup P ⊓ π.ker) (t+1) = ⊥ := by
  rw [shift]
  haveI := Separation.join_normal b.stable Finset.univ
  let T := Finset.univ.sup P ⊓ π.ker
  have first : ⁅T,T⁆ ≤ Finset.univ.sup U := (commutator_mono le_rfl le_top).trans b.central
  exact bot_unique ((derived_mono first t).trans_eq
    ((sum_classes b.stable b.classes Finset.univ).ends h))

end Bounds

end QIso.Separation
