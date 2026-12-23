import Quasigroup.StageAction

/-! Refreshing an old mark after growth in the old generated table.
The rank of a recursive call uses the size of this generated table,
which is exactly unchanged by a refresh. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}

namespace Stage
variable {H K : Stage P} (inc : H.S ⊆ K.S)

def collapse (inc : H.S ⊆ K.S) : H.Orbits → K.Orbits :=
  Quotient.map id (fun _ _ h => P.reach_mono (show (↑H.S : Set α) ⊆ ↑K.S from inc) h)

theorem under (x : α) : collapse inc (H.index x) = K.index x := rfl

variable [Fintype α] [Fintype β]

theorem toRoot : collapse inc H.root = K.root :=
  (K.root_iff _).mpr (inc H.present.choose_spec)

def refresh (inc : H.S ⊆ K.S) (A : Finset H.Orbits) :=
  (A.image (collapse inc)).erase K.root

omit [Fintype α] in
theorem refreshed (A : Finset H.Orbits) : K.root ∉ refresh inc A ∧ (refresh inc A).card ≤ A.card :=
  ⟨notMem_erase _ _,card_erase_le.trans card_image_le⟩

theorem preserves_span {A : Finset H.Orbits} (within : K.S ⊆ H.spanned A) :
    K.spanned (refresh inc A) = H.spanned A := by
  rw [refresh,K.erase]
  apply Subset.antisymm
  · intro x hx
    apply P.gen_le (H.saturated A) _ (K.member.mp hx)
    intro y hy
    rcases hy with e|h
    · exact within ((K.root_iff _).mp e)
    obtain ⟨a,ha,r⟩ := mem_image.mp h
    obtain ⟨x,rfl⟩ := H.onto a
    have hxy := K.same.mp (show K.index x = K.index y from r)
    exact (P.reach_inside (show (↑K.S : Set α) ⊆ ↑(H.spanned A) from within)
      (H.saturated A) hxy).mp (H.contains_name ha)
  intro x hx
  apply P.gen_le (K.saturated _) _ (H.member.mp hx)
  intro y hy
  rcases hy with e|h
  · exact K.contains _ (inc ((H.root_iff _).mp e))
  exact K.contains_name (mem_image_of_mem (collapse inc) h)

theorem remains {A : Finset H.Orbits} (within : K.S ⊆ H.spanned A)
    (more : K.S.card < (H.spanned A).card) : (refresh inc A).Nonempty := by
  by_contra nh
  have h := not_nonempty_iff_eq_empty.mp nh
  have g := preserves_span inc within
  rw [h,K.empty] at g
  exact more.ne (congrArg Finset.card g)

variable {H' K' : Stage Q} (f : Arrow H H') (g : Arrow K K') (inc' : H'.S ⊆ K'.S)

omit [Fintype α] [Fintype β] in
theorem commutes (e : f.e = g.e) (i : H.Orbits) :
    g.action (collapse inc i) = collapse inc' (f.action i) := by
  obtain ⟨x,rfl⟩ := H.onto i
  rw [under,g.name,f.name,under,e]

omit [Fintype α] in
theorem refresh_image (e : f.e = g.e) (A : Finset H.Orbits) :
    (refresh inc A).image g.action = refresh inc' (A.image f.action) := by
  rw [refresh,refresh,image_erase g.action.injective,g.zero,image_image,image_image]
  exact congrArg (fun h => (A.image h).erase K'.root) (funext (commutes inc f g inc' e))

end Stage
end QIso.Geometry
