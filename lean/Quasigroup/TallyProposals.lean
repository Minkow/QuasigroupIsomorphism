import Quasigroup.TallyMenu

/-! Erasure through both nested loops. The order of decoded layouts, point pairs, and all short-list assignments is unchanged. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable (b : Setup α n z s) (V : View (pos H (p::L)) Q)
variable {l : List Axis.{u}} (W : Chart p n z)
  (c : ReadyFor (H.scope p.mark) V.localStage z)
variable (x y : ↥W.U.extension)
variable (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d)

def paired (Z : V.Layouts c) (q : ↥Z.extension × ↥Z.extension) :=
  menu V (W.oneBlock x) (W.oneBlock y) (V.block c Z q.1) (V.block c Z q.2)
    (z^6) ((V.pointGuard W c Z x q.1).meet (V.pointGuard W c Z y q.2))

def layouts (Z : V.Layouts c) := univ.toList.flatMap (paired V W c x y Z)

def proposals := (V.charts W c).flatMap (layouts V W c x y)

theorem erased :
    (proposals V W c x y).map Item.value = V.proposals W c x y := by
  simp only [proposals,layouts,List.map_flatMap,paired,menu_eq,View.proposals]
  rfl

include b ok room in
theorem proposals_good :
    ∀ t ∈ proposals V W c x y, t.Good s l n z := by
  intro t e
  obtain ⟨Z,_,u⟩ := List.mem_flatMap.mp e
  obtain ⟨q,_,v⟩ := List.mem_flatMap.mp u
  exact menu_good b V ok room _ _ _ _ _ _ _ v

include b in
theorem proposals_bound : (proposals V W c x y).length ≤ cap n z := by
  rw [← List.length_map (f := Item.value),erased]
  exact (V.pair_cap W c x y b.ambient
    ((V.charts_cap W c).trans (chart_slots b V c))).trans (pair_slots b _ _)

end QIso.Follow.Tally

