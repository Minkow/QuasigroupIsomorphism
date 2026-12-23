import Quasigroup.AxisRankPeriod
import Quasigroup.AxisRankProduct

/-! For any disjoint copies of one conjugacy class, count the index of the fixed subgroup of a single copy. The estimate depends on the size of this module only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisRank
open Finset
universe u v w
variable {M : Type v} [AddCommGroup M] {I : Type u}
local notation "End" => AddMonoid.End
variable (D : I → End M)
set_option maxHeartbeats 870000

open Cross
variable {G : Type w} [Group G] (ρ : Rep G M)

theorem moved_le {x y : G} (c : IsConj x y) [Finite M] :
    moved (act ρ x) ≤ moved (act ρ y) := by
  obtain ⟨g,e⟩ := isConj_iff.mp c
  let d := act ρ x - 1
  let f := act ρ y - 1
  have h : act ρ g * d = f * act ρ g := by
    unfold d f
    rw [mul_sub,sub_mul,mul_one,one_mul,←map_mul,←map_mul,mul_inv_eq_iff_eq_mul.mp e]
  have k (v : d.range) : act ρ g v.val ∈ f.range := by
    obtain ⟨z,w,rfl⟩ := v
    exact ⟨_,DFunLike.congr_fun h.symm w⟩
  refine Nat.card_le_card_of_injective (fun v : d.range => (⟨_,k v⟩ : f.range)) ?_
  intro v w r
  have e' : act ρ g v.val = act ρ g w.val := congrArg Subtype.val r
  have j (a : M) : act ρ g⁻¹ (act ρ g a) = a := by
    rw [←act_mul,inv_mul_cancel,map_one,AddMonoid.End.one_apply]
  apply Subtype.ext
  rw [←j v.val,e',j]

theorem copies [Finite M] [Fintype I] (s : I → G) {g : G} (same : ∀ i, IsConj g (s i))
    (cub : Cubic (fun i => act ρ (s i) - 1)) :
    moved (act ρ g)^Fintype.card I ≤ Nat.card M^2 := by
  have h := Finset.prod_le_prod' (s := Finset.univ) (fun i _ => moved_le ρ (same i))
  rw [prod_const,card_univ] at h
  exact h.trans (product cub _)

end QIso.AxisRank

