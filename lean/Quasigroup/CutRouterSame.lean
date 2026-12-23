import Quasigroup.CutRouterSwap

/-! The stable derived subgroup of the retained source works simultaneously for all the joint-image tests. Changing a lift only changes a central discrepancy. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CutRouter
open AxisProduct Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι] (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 170000

omit [Finite G] [Fintype ι] in
theorem deep {S : Subgroup G} {x : S} (e : x ∈ finalPart S a) : x.val ∈ finalPart G a := by
  have h : x.val ∈ (finalPart S a).map S.subtype := ⟨x,e,rfl⟩
  rw [finalPart,projection] at h
  exact derived_mono le_top _ h

include central in
theorem in_left (x y : source E) (m : x ∈ finalPart (source E) a) (n : y ∈ finalPart (source E) a) :
    ⁅x,y⁆ ∈ left d central E := by
  obtain ⟨x',hx⟩ := aligned d central E x
  obtain ⟨y',hy⟩ := aligned d central E y
  have h : (π.prod ρ) ⁅x'.val.val,y'.val.val⁆ = (π.prod ρ) ⁅x.val,y.val⁆ := by
    apply Prod.ext
    · change π ⁅_,_⁆ = π ⁅_,_⁆
      rw [map_commutatorElement,map_commutatorElement,hx,hy]
    change ρ ⁅_,_⁆ = ρ ⁅_,_⁆
    rw [swap central hx (left_parts d central E y').1,replace central hy (deep m)]
  have a' := ⁅x',y'⁆.property
  refine ⟨deep ((commutator_le_self _ (commutator_mem_commutator m n))),?_⟩
  change (π.prod ρ) ⁅x.val,y.val⁆ ∈ E.map (diagram d central)
  rw [←h]
  exact a'.2

theorem common : finalPart (source E) a ≤ left d central E := by
  have r : Nat.card (⊤ : Subgroup (source E)) < 2^(a+1) :=
    ((Subgroup.card_le_card_group _).trans ((Subgroup.card_le_card_group _).trans d.mass)).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self a))
  exact (stable _ r).symm.le.trans
    (commutator_le.mpr fun x m y n => in_left d central E x y m n)

end QIso.CutRouter

