import Quasigroup.CutAdjust

/-! The whole preimage differs from its perfect normal subdirect subgroup only by the center. The bound is obtained before any identification of isomorphic representations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable [H.Normal] (q : ∀ i, Component (X i)) (sur : ∀ i, H.map (π i) = ⊤)
  (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

variable [Fintype I]

include q sur sep

theorem central_remainder : H ⊔ center G = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨n,a,b⟩ := adjust π q sur x Finset.univ
  have u : n⁻¹*x ∈ center G := by
    apply mem_center_iff.mpr
    intro y
    apply sep
    intro i
    rw [map_mul,map_mul _ (n⁻¹*x) y]
    exact mem_center_iff.mp (b i (Finset.mem_univ _)) _
  simpa using (H ⊔ center G).mul_mem
    (show n ∈ H ⊔ center G from (le_sup_left : H ≤ H ⊔ center G) a) ((le_sup_right : center G ≤ H ⊔ center G) u)

theorem one_derived (pf : Perfect H) : H = ⁅(⊤ : Subgroup G),⊤⁆ := by
  refine le_antisymm (pf.ge.trans (commutator_mono le_top le_top)) ?_
  exact Normal.commutator_le_of_self_sup_commutative_eq_top
    (central_remainder π q sur sep) (center.isMulCommutative _)

omit q [H.Normal] in
theorem center_price [∀ i, Finite (X i)] : Nat.card (center G) ≤ ∏ i, Nat.card (center (X i)) := by
  let z (x : center G) (i : I) : center (X i) := ⟨π i x.val,by
    apply mem_center_iff.mpr
    intro h
    obtain ⟨g,rfl⟩ := onto_of_map (sur i) h
    rw [←map_mul,←map_mul,mem_center_iff.mp x.property]⟩
  rw [←Nat.card_pi]
  exact Nat.card_le_card_of_injective z (fun x y e => Subtype.ext
    (sep _ _ (fun i => congrArg Subtype.val (congrFun e i))))

theorem center_cost [Finite G] [∀ i, Finite (X i)] : H.index ≤ ∏ i, Nat.card (center (X i)) := by
  have h := relIndex_sup_left (center G) H
  rw [central_remainder π q sur sep,relIndex_top_right] at h
  rw [h]
  exact (Nat.le_of_dvd Nat.card_pos (relIndex_dvd_card H _)).trans (center_price π sur sep)

end QIso.Cut

