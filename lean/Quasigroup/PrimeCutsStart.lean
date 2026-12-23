import Quasigroup.PrimeCutsDefault
import Quasigroup.SiftCost

/-! From a faithful finite action we get a base and a short generating list. The existence proof can use the full group list, but a supplied generating list works without full enumeration. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))
open Short Schreier Glue Shifts Wiring.Copies
variable [Finite G] {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
  (T : Board G) (V : List Y) (S : List G) (m : ℕ)

omit [Finite G] [DecidableEq Y] in
theorem seed [FaithfulSMul G Y] :
    ∃ V : List Y, Sims.Base (⊤ : Subgroup G) V ∧ V.length = Nat.card Y := by
  letI := Fintype.ofFinite Y
  exact ⟨Finset.univ.toList,Sims.base_of_all (by simp),by simp [Nat.card_eq_fintype_card]⟩

theorem shorten (v : Sims.Base (⊤ : Subgroup G) V) (s : groupOf S = ⊤)
    (size : Nat.card G ≤ 2^q) : ∃ U : List G, U.Sublist S ∧ groupOf U = ⊤ ∧ U.length ≤ q := by
  have f := Sims.decides (le_refl (Nat.card Y)) v
  refine ⟨_,Short.contained _ _,(Short.generates f S).trans s,?_⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (Short.short f S).trans
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans size

omit [Finite Y] [DecidableEq Y] in
theorem initial : ∃ S : List G, groupOf S = ⊤ := by
  letI := Fintype.ofFinite G
  refine ⟨Finset.univ.toList,top_unique ?_⟩
  intro g _
  exact Subgroup.subset_closure (by simp : g ∈ {x | x ∈ (Finset.univ : Finset G).toList})

end QIso.PrimeCuts

