import Quasigroup.ZGain

/-! Return to actual table entries. A successful name selects every
original index on its direction, and the generated table has the
promised lower bound even when many indices share a name. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank FSize Entropy Window
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {P : Table α} {A : Finset Ω} {M k h C s : ℕ}

namespace OrbitRows
variable {D : Stable A s} (H : OrbitRows P D C M)
    {X : Type w} (i : X ↪ ↥A) (S : Finset X)

theorem many : M * S.card ≤ (H.generated i S).card := by
  let f (x : X) := fibre H.index (i x).val
  have disj : (↑S : Set X).PairwiseDisjoint f := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun a ha hb => ne (i.injective (Subtype.ext
      ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)))
  have inc : S.biUnion f ⊆ H.generated i S := by
    intro a ha
    obtain ⟨x,hx,e⟩ := mem_biUnion.mp ha
    exact mem_filter.mpr ⟨mem_univ _,P.seed _ (Or.inr ⟨x,hx,(mem_filter.mp e).2⟩)⟩
  refine le_trans ?_ (card_le_card inc)
  rw [card_biUnion disj,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => H.low _

theorem gen_is_closed : P.Closed ↑(H.generated i S) := by
  simp only [generated,coe_filter,mem_univ,true_and]
  exact P.gen_closed _

theorem gen_base : M ≤ (H.generated i S).card :=
  (H.low H.root).trans (card_le_card fun _ hx =>
    mem_filter.mpr ⟨mem_univ _,P.seed _ (Or.inl (mem_filter.mp hx).2)⟩)

end OrbitRows
namespace Layout
variable [Fintype Ω] {G : OrbitData P Ω C M} {vy : VeblenYoung.{v}}
    (U : Layout G A s k h vy)

abbrev picked := U.selected.selected
abbrev embedding := U.U.D.inject k U.U.start
def extension := U.U.H.generated U.embedding U.picked

theorem K1 : P.Closed ↑U.extension ∧ M * U.picked.card ≤ U.extension.card :=
  ⟨U.U.H.gen_is_closed _ _,U.U.H.many _ _⟩

theorem labels (d : U.selected.labels.Names) :
    U.picked.filter (fun x => U.U.F.label x = d.val) = U.U.F.sources d.val := by
  ext i
  simp only [picked,mem_filter,Words.Selection.chosen_iff,Scene.sources]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  exact fun h => ⟨⟨h.1,h.2.symm ▸ d.property⟩,h.2⟩

theorem batch_bound (d : U.selected.labels.Names) :
    (U.U.H.generated U.embedding
      (U.picked.filter fun x => U.U.F.label x = d.val)).card ≤ M*C^(b h C+3) := by
  rw [U.labels d]
  exact U.U.generated _

theorem occupied (d : U.selected.labels.Names) : (U.U.F.sources d.val).Nonempty := by
  obtain ⟨_,a,e,_⟩ := d.property
  obtain ⟨x,hx,k⟩ := mem_image.mp ((U.seeds.occurs vy (by decide) d.val).mpr ⟨a,e⟩)
  exact ⟨x,mem_filter.mpr ⟨hx,k⟩⟩

theorem named (x) (hx : x ∈ U.picked) : ∃ d : U.selected.labels.Names, U.U.F.label x = d.val :=
  ⟨⟨_,((U.selected.chosen_iff x).mp hx).2⟩,rfl⟩

end Layout
end QIso.Geometry
