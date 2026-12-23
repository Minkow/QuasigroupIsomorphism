import Quasigroup.RetainedGroup
import Quasigroup.SupportedSL

/-! The small-index conclusion in three groups of coordinates.
The number of discarded field coordinates is counted in the
original matrix field, even for additive root intersections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Module LinearMap
open Matrix (SpecialLinearGroup)
universe u v w t
variable {K : Type u} [Field K] {N : Type v} [Fintype N] [DecidableEq N]
    {P : Subgroup (SpecialLinearGroup N K)}

open BlockTest BlockTest.Standard
attribute [local instance] Standard.action
local instance : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a = b)
variable {J : Fin 3 → Type w} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [Finite K] {r : ℕ}

theorem three_coordinates (p : ℕ) [Fact p.Prime] [ch : CharP K p] (Q : Subgroup (GroupOf K J))
    (big : ∀ i, 8*r < Fintype.card (J i))
    (cost : ∀ i, Q.index^2 < Nat.card K ^ (Fintype.card (J i) * (r+1))) :
    ∃ B : Block Q, B.s ≤ 24*r := by
  letI ne (i : Fin 3) : Nonempty (J i) := Fintype.card_pos_iff.mp
    (lt_of_le_of_lt (Nat.zero_le _) (big i))
  have other (i : Fin 3) : ∃ j, j ≠ i := by
    obtain ⟨j,_,a⟩ := third i i
    exact ⟨j,a⟩
  let R := roots p K J other
  have large (i : Fin 3) : 8*r < finrank K (Standard.Part K J i) := by
    rw [finrank_pi]
    exact big i
  obtain ⟨U,W,h⟩ := retain R Q p (fun i => lt_of_le_of_lt (Nat.zero_le _) (large i))
    (r := r) (fun i => by rw [finrank_pi]; exact cost i)
  let T := (finBasis K (Retained.rest W)).equivFun.symm
  let s := finrank K (Retained.rest W)
  let L := Retained.indices U
  let F := (rearrange K L).prodCongr T
  let e := F.trans (h.place.trans (rearrange K J).symm)
  refine ⟨⟨Sigma L,s,e,?_⟩,h.total_loss⟩
  intro g
  obtain ⟨a,ha,k⟩ := h.small_group p large g
  refine ⟨a,ha,fun v w => ?_⟩
  apply (rearrange K J).injective
  change a • h.place (rearrange K L v,T w) =
    rearrange K J ((rearrange K J).symm (h.place (rearrange K L (g.val *ᵥ v),T w)))
  rw [k,LinearEquiv.apply_symm_apply,acts,LinearEquiv.symm_apply_apply]

end QIso.SmallIndex
