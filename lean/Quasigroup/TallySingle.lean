import Quasigroup.TallyGuides

/-! A singleton guesses one orbit name. Its target mark is bounded by the order of the ambient table even if it is larger than the source mark. -/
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
variable {l : List Axis.{u}} (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d)

theorem orbit_le : Fintype.card H.Orbits ≤ Fintype.card α :=
  (Nat.le_mul_of_pos_right _ H.positive).trans H.orbit_mass

include b in
theorem points : n ≤ cap n z :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (square b)

def single (i : H.Orbits) : Batch (enlarged H (p::L) {i}) Q :=
  ⟨0,V.top.toList.map (fun j => named V (V.oneGuide i j))⟩

theorem single_eq (i : H.Orbits) (hi : i ∈ p.mark) :
    (single V i).release p.mark.card = (V.single i hi).branches := by
  rw [View.single]
  apply Batch.indexed
  simp only [single,List.map_map,Function.comp_def,erase_named,View.takeOne]

include b ok room in
theorem single_good (i : H.Orbits) : (single V i).Good s l n z := by
  refine ⟨Nat.zero_le _,?_,Batch.raw_map (fun j => named_good b V ok room _ b.positive)⟩
  rw [single,List.length_map,length_toList]
  exact (card_le_univ _).trans (orbit_le.trans (b.ambient.trans (points b)))

end QIso.Follow.Tally

