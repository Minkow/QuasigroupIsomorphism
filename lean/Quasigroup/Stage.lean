import Quasigroup.OrbitSpan

/-! Concrete orbit names for a nonempty known subtable in the
currently located table. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}

structure Stage (P : Table α) where
  S : Finset α
  present : S.Nonempty
  closed : P.Closed ↑S

namespace Stage
variable (H : Stage P)

def relation : Setoid α :=
  ⟨P.Reach ↑H.S,⟨.refl,fun h => .symm h,fun h t => .trans h t⟩⟩

abbrev Orbits := Quotient H.relation
def index : α → H.Orbits := Quotient.mk H.relation

theorem onto : Function.Surjective H.index := Quotient.mk_surjective

theorem same {x y : α} : H.index x = H.index y ↔ P.Reach ↑H.S x y :=
  ⟨Quotient.exact,Quotient.sound (s := H.relation)⟩

def root := H.index H.present.choose

theorem positive : 0 < H.S.card := card_pos.mpr H.present

variable [Fintype α]

theorem root_iff (x : α) : H.index x = H.root ↔ x ∈ H.S := by
  have a := H.present.choose_spec
  rw [root,H.same]
  constructor
  · exact fun e => (P.reach_inside (Set.Subset.refl _) H.closed e).mpr a
  intro hx
  have t := (P.div_closed H.closed (finite_toSet _) hx a).2
  have g := Table.Reach.left (P := P) t x
  rwa [P.solve_right] at g

theorem low (i : H.Orbits) : H.S.card ≤ (fibre H.index i).card := by
  obtain ⟨x,rfl⟩ := H.onto i
  exact P.orbit_size _ _ x (fun y hy => mem_filter.mpr ⟨mem_univ _,H.same.mpr hy.symm⟩)

def spanned (T : Finset H.Orbits) : Finset α :=
  univ.filter fun x => x ∈ P.gen {y | H.index y = H.root ∨ H.index y ∈ T}

theorem member {T : Finset H.Orbits} {x : α} : x ∈ H.spanned T ↔
    x ∈ P.gen {y | H.index y = H.root ∨ H.index y ∈ T} :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem saturated (T : Finset H.Orbits) : P.Closed ↑(H.spanned T) := by
  simpa only [spanned,coe_filter,mem_univ,true_and] using
    P.gen_closed {y | H.index y = H.root ∨ H.index y ∈ T}

theorem contains (T : Finset H.Orbits) : H.S ⊆ H.spanned T :=
  fun x hx => H.member.mpr (P.seed _ (Or.inl ((H.root_iff x).mpr hx)))

theorem contains_name {T : Finset H.Orbits} {x : α} (e : H.index x ∈ T) : x ∈ H.spanned T :=
  H.member.mpr (P.seed _ (Or.inr e))

theorem empty : H.spanned ∅ = H.S := by
  apply Subset.antisymm _ (H.contains ∅)
  intro a ha
  exact P.gen_le H.closed (fun x hx => (H.root_iff x).mp (hx.resolve_right
    (notMem_empty _))) (H.member.mp ha)

theorem erase (T : Finset H.Orbits) : H.spanned (T.erase H.root) = H.spanned T := by
  have e : {y | H.index y = H.root ∨ H.index y ∈ T.erase H.root} =
      {y | H.index y = H.root ∨ H.index y ∈ T} := by
    ext x
    simp only [Set.mem_setOf_eq,mem_erase]
    tauto
  rw [spanned,spanned,e]

theorem whole {T : Finset H.Orbits} {x y : α} (hx : x ∈ H.spanned T)
    (same : H.index x = H.index y) : y ∈ H.spanned T :=
  (P.reach_inside (show (↑H.S : Set α) ⊆ ↑(H.spanned T) from H.contains T)
    (H.saturated T) (H.same.mp same)).mp hx

end Stage
end QIso.Geometry
