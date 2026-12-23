import Quasigroup.LayoutExit

/-! The auxiliary linear action alone determines all refined names.
Agreement on that action imposes no artificial agreement of point maps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Glue
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k h C s z : ℕ} {G : OrbitData P Ω C M}
    {vy : VeblenYoung.{v}}

variable {β : Type w} [Fintype β] {Γ : Type v} [DecidableEq Γ] [Fintype Γ]
    {Q : Table β} {B : Finset Γ} {J : OrbitData Q Γ C M}
    {L : Layout G A s k h vy} {Z : Layout J B s k h vy}

namespace Layout
structure Aligned (L : Layout G A s k h vy) (Z : Layout J B s k h vy)
    (e : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V) : Prop where
  iso : L.table.Iso Z.table e
  base : ∀ x : ↥L.extension, x.val ∈ G.known ↔ (e x).val ∈ J.known
  tokens : ∀ x a, a ∈ L.positions x ↔ g a ∈ Z.positions (e x)

namespace Aligned
variable {e d : ↥L.extension ≃ ↥Z.extension} {g : L.selected.V ≃+ Z.selected.V}
    (r : Aligned L Z e g) (src : G.Valid) (tgt : J.Valid)

include r in
theorem positions_eq (x : ↥L.extension) :
    g '' L.positions x = Z.positions (e x) := by
  ext y
  obtain ⟨a,rfl⟩ := g.surjective y
  refine Iff.trans ?_ (r.tokens x a)
  exact ⟨by rintro ⟨t,ht,q⟩; exact g.injective q ▸ ht,Set.mem_image_of_mem g⟩

include r in
theorem colors :
    Glue.Transport L.table Z.table ↑(L.base src).S ↑(Z.base tgt).S L.colors Z.colors e := by
  refine ⟨r.iso,fun x => (L.in_base src x).trans ((r.base x).trans (Z.in_base tgt (e x)).symm),?_⟩
  intro x y
  rw [L.match_color,Z.match_color,← r.base x,← r.base y,← r.positions_eq,← r.positions_eq,
    (Set.image_injective.mpr g.injective).eq_iff]

include r in
theorem transported :
    Glue.Transport L.table Z.table ↑(L.base src).S ↑(Z.base tgt).S
      (L.family src).E (Z.family tgt).E e := (r.colors src tgt).done

include r in
theorem same_action (q : Aligned L Z d g) :
    (r.transported src tgt).action = (q.transported src tgt).action := by
  apply (r.transported src tgt).determines
  apply (r.colors src tgt).follows (q.colors src tgt) _ (Fintype.card ↥Z.extension)
  intro x
  rw [Z.match_color,← r.base,← q.base,← r.positions_eq,← q.positions_eq]
  simp

end Aligned
end Layout

namespace Correspondence
variable {f : Correspondence G J A B}

theorem Matches.align (m : f.Matches L Z) :
    ∃ (e : ↥L.extension ≃ ↥Z.extension) (g : L.selected.V ≃+ Z.selected.V),
      (∀ x, (e x).val = f.e x.val) ∧ Layout.Aligned L Z e g ∧
      L.selected.labels.Preserves Z.selected.labels g.toEquiv := by
  obtain ⟨_,_,_,_,_,_,onT,i,indices,_,chosen,_,g,_,_,labels,atName⟩ := m
  have ok (x) : x ∈ L.extension ↔ f.e x ∈ Z.extension := by rw [← onT]; simp
  let e := f.e.subtypeEquiv ok
  refine ⟨e,g,fun _ => rfl,⟨Table.restrict_iso L.K1.1 Z.K1.1 f.iso ok,?_,?_⟩,labels⟩
  · intro x
    change G.index x.val = G.root ↔ J.index (f.e x.val) = J.root
    rw [← f.name,← f.zero,f.w.e.injective.eq_iff]
  intro x a
  have eq (u : L.Indices) :
      G.index x.val = (L.embedding u).val ↔ J.index (e x).val = (Z.embedding (i u)).val := by
    change _ ↔ J.index (f.e x.val) = _
    rw [← f.name,← indices,f.w.sub_apply,f.w.e.injective.eq_iff]
  constructor
  · rintro ⟨u,hu,w,d⟩
    exact ⟨i u,chosen ▸ mem_image_of_mem i hu,(eq u).mp w,(atName u a).mp d⟩
  rintro ⟨v,hv,w,d⟩
  rw [← chosen] at hv
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
  exact ⟨u,hu,(eq u).mpr w,(atName u a).mpr d⟩

end Correspondence
end QIso.Geometry
