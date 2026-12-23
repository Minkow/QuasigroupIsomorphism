import Quasigroup.PermBlocks

/-!
# A five-letter proof of simplicity

For a moved letter a, commute with the cycle (a, ga, b), choosing
b outside {a, ga, g²a}. The two supports intersect at ga. This reduces
the general simplicity assertion to the five-letter case in mathlib.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Equiv Perm Subgroup Finset
universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

local instance (priority := high) subtypeCount (S : Finset α) : Fintype ↥S :=
  Subtype.fintype (fun x => x ∈ S)

def includeAlt (S : Finset α) : alternatingGroup ↥S →* alternatingGroup α :=
  (ofSubtype.comp (alternatingGroup ↥S).subtype).codRestrict _ fun g =>
    Perm.mem_alternatingGroup.mpr
      ((sign_ofSubtype g.val).trans (Perm.mem_alternatingGroup.mp g.property))

theorem supported (g : alternatingGroup α) (S : Finset α) (h : g.val.support ⊆ S) :
    ∃ x, includeAlt S x = g := by
  have moved : ∀ a, g.val a ≠ a → a ∈ S := fun _ ha => h (mem_support.mpr ha)
  have stable (a : α) : g.val a ∈ S ↔ a ∈ S := by
    by_cases e : g.val a = a
    · rw [e]
    exact iff_of_true (moved _ (fun he => e (g.val.injective he))) (moved _ e)
  let t := g.val.subtypePerm (p := (· ∈ S)) stable
  have extn : ofSubtype t = g.val := ofSubtype_subtypePerm stable moved
  have ht : t ∈ alternatingGroup ↥S := by
    rw [Perm.mem_alternatingGroup,← sign_ofSubtype,extn]
    exact g.property
  exact ⟨⟨t,ht⟩,Subtype.ext extn⟩

theorem small_comm (h5 : 5 ≤ Fintype.card α) (g : alternatingGroup α) (ne : g ≠ 1) :
    ∃ h : alternatingGroup α, ⁅g,h⁆ ≠ 1 ∧ (⁅g,h⁆ : alternatingGroup α).val.support.card ≤ 5 := by
  have mov : ∃ a, g.val a ≠ a := by
    by_contra! fix
    exact ne (Subtype.ext (Equiv.ext fix))
  obtain ⟨a,ha⟩ := mov
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,g.val a,g.val (g.val a)} : Finset α).card < univ.card by
      rw [card_univ]
      exact lt_of_le_of_lt card_le_three (by omega))
  simp only [mem_insert,mem_singleton,not_or] at hb
  let t := swap a b * swap a (g.val a)
  have cyc : IsThreeCycle t := isThreeCycle_swap_mul_swap_same (Ne.symm hb.1) ha.symm hb.2.1
  let h : alternatingGroup α := ⟨t,cyc.mem_alternatingGroup⟩
  have at_a : t a = g.val a := by
    rw [show t = swap a b * swap a (g.val a) from rfl,mul_apply,swap_apply_left,
      swap_apply_of_ne_of_ne ha (Ne.symm hb.2.1)]
  have at_g : t (g.val a) = b := by simp [t]
  refine ⟨h,?_,?_⟩
  · intro eq
    have e := congrArg (fun k : alternatingGroup α => k.val a)
      (commutatorElement_eq_one_iff_mul_comm.mp eq)
    change g.val (t a) = t (g.val a) at e
    rw [at_a,at_g] at e
    exact hb.2.2 e.symm
  · let D := (g.val * t * g.val⁻¹).support
    have hd : D.card = 3 := card_support_conj.trans cyc.card_support
    have pos : 0 < (D ∩ t.support).card := by
      refine card_pos.mpr ⟨g.val a,mem_inter.mpr ⟨?_,mem_support.mpr (at_g.trans_ne hb.2.1)⟩⟩
      rw [show D = _ from support_conj (σ := g.val) (τ := t)]
      exact Finset.mem_map.mpr ⟨a,mem_support.mpr (at_a.trans_ne ha),rfl⟩
    have bound : (D ∪ t.support).card ≤ 5 := by
      have key := card_union_add_card_inter D t.support
      rw [hd,cyc.card_support] at key
      omega
    apply le_trans _ bound
    apply card_le_card
    change (g.val*t*g.val⁻¹*t⁻¹).support ≤ D ⊔ t.support
    exact (support_mul_le _ _).trans (by rw [support_inv])

theorem alt_simple (h5 : 5 ≤ Fintype.card α) : IsSimpleGroup (alternatingGroup α) := by
  letI := alternatingGroup.nontrivial_of_three_le_card (α := α) (by omega)
  constructor
  intro N hn
  by_cases e : N = ⊥
  · exact .inl e
  right
  obtain ⟨g,hg⟩ := ne_bot_iff_exists_ne_one.mp e
  obtain ⟨h,ne,hc⟩ := small_comm h5 g.val (fun he => hg (Subtype.ext he))
  have hk : ⁅g.val,h⁆ ∈ N := by
    rw [commutatorElement_def, mul_assoc g.val, mul_assoc g.val]
    exact N.mul_mem g.property (hn.conj_mem _ (N.inv_mem g.property) _)
  obtain ⟨S,sub,c⟩ := exists_superset_card_eq hc h5
  obtain ⟨x,hx⟩ := supported _ S sub
  let f : ↥S ≃ Fin 5 := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans c)
  haveI := (Equiv.altCongrHom f).isSimpleGroup
  have full : N.comap (includeAlt S) = ⊤ := by
    apply (hn.comap (includeAlt S)).eq_bot_or_eq_top.resolve_left
    intro empty
    have mem : x ∈ N.comap (includeAlt S) := by rw [mem_comap,hx]; exact hk
    rw [empty,mem_bot] at mem
    exact ne (hx.symm.trans (by rw [mem,map_one]))
  let t := swap (f.symm 0) (f.symm 1) * swap (f.symm 0) (f.symm 2)
  have cyc : IsThreeCycle t := isThreeCycle_swap_mul_swap_same
    (f.symm.injective.ne (by decide)) (f.symm.injective.ne (by decide))
    (f.symm.injective.ne (by decide))
  let y : alternatingGroup ↥S := ⟨t,cyc.mem_alternatingGroup⟩
  have small : IsThreeCycle (includeAlt S y).val := by
    change IsThreeCycle (ofSubtype t)
    rw [← card_support_eq_three_iff,support_ofSubtype,card_map,cyc.card_support]
  apply top_unique
  rw [← small.alternating_normalClosure h5]
  apply normalClosure_le_normal
  exact Set.singleton_subset_iff.mpr
    (show y ∈ N.comap (includeAlt S) by rw [full]; trivial)

end QIso.Factors
