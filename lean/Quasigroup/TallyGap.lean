import Quasigroup.TallyRapid

/-! Before deduplicating gap candidates, charge every assignment on the support of the failed probe. At most z^12 source names are involved. -/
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
variable {l : List Axis.{u}} (F : Drop p z)

def assignments := (Fintype.card V.localStage.Orbits)^F.F.args.card

def gap : Batch (revise p L F.small) Q :=
  if h : V.localStage.Slow z then
    ⟨assignments V F,(V.smallerTargets F h).toList.map
      (fun B => Item.simple (V.retag F.small (V.up B)))⟩
  else Batch.empty

theorem gap_eq :
    (gap V F).release (p.tuples F.F.args.card) = (V.gap F).branches := by
  rw [gap,View.gap]
  split
  · apply Batch.indexed
    rw [List.map_map]
    rfl
  simp [Batch.empty,Batch.release,Fork.nil]

include b in
theorem gap_good : (gap V F).Good s l n z := by
  rw [gap]
  split
  next h =>
    have u : assignments V F ≤ cap n z :=
      (Nat.pow_le_pow_left (target_names b V) F.F.args.card).trans
        ((Nat.pow_le_pow_right b.positive F.length).trans (probes b))
    refine ⟨u.trans (Nat.le_add_right _ _),?_,Batch.raw_map (fun _ => Item.plain _)⟩
    dsimp only
    rw [List.length_map,length_toList]
    exact F.F.count.trans u
  exact Batch.zero

end QIso.Follow.Tally

