import Quasigroup.LayoutTable

/-! The actual direction data supply the starting size conditions.
The old table and a single direction generate a small subtable even
when an orbit has several nonzero vector representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Glue
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {A : Finset Ω} {M k h C s z : ℕ} {G : OrbitData P Ω C M}
    {vy : VeblenYoung.{v}}

namespace Layout
open ZScale
variable {G : OrbitData P Ω (bound z) M} (L : Layout G A (z^12) k (depth z) vy)
    (ok : G.Valid)

theorem small_seed (hz : large z) (x : ↥L.extension) (hx : x ∈ L.generators) :
    Glue.Small L.table ↑(L.base ok).S L.colors (M*2^(z^6)) x := by
  unfold Glue.Small
  rw [Table.gen_inside]
  by_cases old : x.val ∈ G.known
  · have sub : (Subtype.val '' (↑(L.base ok).S ∪ block L.colors x)) ⊆ G.known := by
      rintro _ ⟨y,m,rfl⟩
      rw [(L.permanent ok).at_root ((L.in_base ok _).mpr old),Set.union_self] at m
      exact (L.in_base ok _).mp m
    exact (Set.ncard_le_ncard (P.gen_le ok.closed sub)).trans
      (ok.size.trans_le (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨i,hi,name⟩ := (show x.val ∈ L.starts L.picked from hx).resolve_left old
  obtain ⟨a,ha⟩ := ((L.selected.chosen_iff i).mp hi).2
  let d : L.selected.labels.Names := ⟨L.U.F.label i,a,ha⟩
  let B := L.picked.filter (fun t => L.U.F.label t = d.val)
  have inc : (Subtype.val '' (↑(L.base ok).S ∪ block L.colors x)) ⊆ L.starts B := by
    rintro _ ⟨y,u,rfl⟩
    rcases u with m|w
    · exact Or.inl ((L.in_base ok _).mp m)
    have inside : a ∈ L.positions y := ((L.match_color x y).mp w).2 ▸
      (show a ∈ L.positions x from ⟨i,hi,name,ha⟩)
    obtain ⟨t,ht,eq,r⟩ := inside
    exact Or.inr ⟨t,mem_filter.mpr ⟨ht,L.selected.labels.single r ha⟩,eq⟩
  apply le_trans (Set.ncard_le_ncard (P.gen_mono inc))
  rw [L.started B,Set.ncard_coe_finset]
  exact L.small_batches hz d

theorem partition (hz : large z) :
    (∃ x y, Escape L.table ↑(L.base ok).S (L.family ok).E (M*2^(z^6)) x y) ∨
    ∀ x, Glue.Small L.table ↑(L.base ok).S (L.family ok).E (M*2^(z^6)) x :=
  once L.table _ L.colors _ (L.permanent ok) L.generates (L.small_seed ok hz)

end Layout
end QIso.Geometry
