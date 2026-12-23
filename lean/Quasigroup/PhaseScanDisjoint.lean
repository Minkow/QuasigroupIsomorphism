import Quasigroup.PhaseScanMinimum

/-! Before the first overlap all left translates of the old orbit are pairwise disjoint. They inject into the enlarged orbit without any commutativity assumption. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

variable {g : G}

omit [DecidableEq X] in
theorem First.disjoint {u : ℕ × X} (f : First g S x u) {i j : Fin u.1}
    {y z : ↥(orbit S x)} (lt : i < j) (e : g^i.val • y.val = g^j.val • z.val) : False := by
  have h : g^(j.val-i.val) • z.val = y.val := by
    apply (MulAction.bijective (g^i.val)).injective
    dsimp only
    rw [←mul_smul,←pow_add,Nat.add_sub_of_le (by omega),e]
  have b := f.least (j.val-i.val) z.val (by omega) ⟨z.property,by rw [h]; exact y.property⟩
  omega

omit [DecidableEq X] in
theorem First.pack {u : ℕ × X} (f : First g S x u) :
    Nat.card ↥(orbit S x) * u.1 ≤ Nat.card ↥(orbit (g::S) x) := by
  let O := ↥(orbit S x)
  let V := ↥(orbit (g::S) x)
  have m : g ∈ groupOf (g::S) := subset_closure (List.mem_cons_self ..)
  let k : O × Fin u.1 → V := fun p => ⟨g^p.2.val • p.1.val,
    step ((groupOf _).pow_mem m _) (enter p.1.property)⟩
  rw [←Nat.card_fin u.1,←Nat.card_prod]
  apply Nat.card_le_card_of_injective k
  rintro ⟨y,i⟩ ⟨z,j⟩ e
  have a : g^i.val • y.val = g^j.val • z.val := congrArg Subtype.val e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (f.disjoint lt a).elim
  · subst j
    exact Prod.ext (Subtype.ext ((MulAction.bijective (g^i.val)).injective a)) rfl
  · exact (f.disjoint gt a.symm).elim

end QIso.PhaseScan

