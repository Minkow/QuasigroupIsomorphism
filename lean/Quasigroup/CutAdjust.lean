import Quasigroup.CutDependence

/-! One row can be corrected without disturbing earlier rows, or agreement modulo their centers already implies agreement on that row. -/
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

def scalar (i : I) := (center (X i)).comap (π i)

variable [H.Normal] (q : ∀ i, Component (X i)) (sur : ∀ i, H.map (π i) = ⊤)

include q sur

theorem forced (i j : I) (small : (H ⊓ (π j).ker).map (π i) ≠ ⊤) :
    scalar π j ≤ scalar π i := by
  apply map_le_iff_le_comap.mp
  apply central_step (q i) (sur i) inferInstance small
  apply commutator_le.mpr
  intro x _ y hy
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
  exact mem_center_iff.mp hy _

theorem independent (i : I) (s : Finset I)
    (ok : ∀ j ∈ s, (H ⊓ (π j).ker).map (π i) = ⊤) :
    (H ⊓ ⨅ j ∈ s, (π j).ker : Subgroup G).map (π i) = ⊤ := by
  have t (j : I) (a : j ∈ s) : (π j).ker.map (π i) = ⊤ :=
    top_unique ((ok j a).ge.trans (map_mono inf_le_right))
  have z := Diagonal.many s (π i) (fun j => (π j).ker) (onto_of_map (sur i))
    (fun j => inferInstance) (q i).perfect t
  haveI : (⨅ j ∈ s, (π j).ker : Subgroup G).Normal :=
    normal_iInf_normal fun _ => normal_iInf_normal fun _ => inferInstance
  exact Diagonal.intersection _ _ _ (q i).perfect (sur i) z

theorem adjust (x : G) (s : Finset I) :
    ∃ n ∈ H, ∀ j ∈ s, n⁻¹*x ∈ scalar π j := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,H.one_mem,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨g,hg,u⟩ := ih
    by_cases h : ∀ j ∈ s, (H ⊓ (π j).ker).map (π i) = ⊤
    · have v := independent π q sur i s h
      obtain ⟨t,ht,e⟩ := mem_map.mp (v.symm ▸ mem_top (π i (g⁻¹*x)))
      refine ⟨g*t,H.mul_mem hg ht.1,?_⟩
      intro j hj
      rw [mul_inv_rev,mul_assoc]
      rcases Finset.mem_insert.mp hj with rfl|a
      · change π j _ ∈ center _
        rw [map_mul,map_inv,e,inv_mul_cancel]
        exact one_mem _
      have z : t ∈ (π j).ker := mem_iInf.mp (mem_iInf.mp ht.2 j) a
      exact (scalar π j).mul_mem ((scalar π j).inv_mem (ker_le_comap _ _ z)) (u j a)
    push Not at h
    obtain ⟨j,hj,t⟩ := h
    refine ⟨g,hg,?_⟩
    rw [Finset.forall_mem_insert]
    exact ⟨forced π q sur i j t (u _ hj),u⟩

end QIso.Cut

