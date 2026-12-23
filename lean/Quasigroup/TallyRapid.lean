import Quasigroup.TallySingle

/-! A rapid source move uses at most two names. All assignments on the target are charged before the cardinality check. -/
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
variable (T : Finset (H.scope p.mark).Orbits)

include b in
theorem target_names : Fintype.card V.localStage.Orbits ≤ n :=
  orbit_le.trans ((V.stage.local_card _).trans b.ambient)

def rapid : Batch (enlarged H (p::L) (p.lift T)) Q :=
  ⟨0,univ.toList.map (fun j => named V (V.tupleGuide T j))⟩

theorem rapid_eq :
    (rapid V T).release (p.tuples T.card) = (V.rapid T).branches := by
  rw [View.rapid]
  apply Batch.indexed
  simp only [rapid,List.map_map,Function.comp_def,erase_named]
  rfl

include b ok room in
theorem rapid_good (h : (H.scope p.mark).Rapid z T) : (rapid V T).Good s l n z := by
  have l : T.card ≤ 2 := h.2.2.1
  refine ⟨Nat.zero_le _,?_,Batch.raw_map (fun j => named_good b V ok room (V.tupleGuide T j) ?_)⟩
  · rw [rapid,List.length_map,length_toList,card_univ]
    unfold View.Tuple
    rw [Fintype.card_fun,Fintype.card_coe]
    exact (Nat.pow_le_pow_left (target_names b V) T.card).trans
      ((Nat.pow_le_pow_right b.positive l).trans (square b))
  change (univ : Finset ↥T).toList.length ≤ n
  rw [length_toList,card_univ,Fintype.card_coe]
  exact l.trans b.ready.lowerN

end QIso.Follow.Tally

