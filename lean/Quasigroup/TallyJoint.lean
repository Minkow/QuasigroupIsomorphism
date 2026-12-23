import Quasigroup.TallyGap

/-! A ticket is charged whether or not it decodes. For every successful decoding, include the actual inner comparison count without assuming that any placement survives. -/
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

variable (tight : Stage.BoundedBlocks W.U)

def join (Z : V.Layouts c) : Item (enlarged H (p::L) W.picked) Q :=
  Item.compare (V.adjoin W c tight Z) (V.interior W c Z tight)

def joint : Batch (enlarged H (p::L) W.picked) Q :=
  if h : ReadyFor (H.scope p.mark) V.localStage z then
    ⟨(V.pool z).card,(V.charts W h).map (join V W h tight)⟩
  else Batch.empty

theorem joint_eq :
    (joint V W tight).release (tickets n z) = (V.joint W tight).branches := by
  rw [joint,View.joint]
  split
  · apply Batch.cap_eq
    rw [List.map_map]
    rfl
  simp [Batch.empty,Batch.release,Fork.nil]

include b c in
theorem pool : (V.pool z).card ≤ cap n z :=
  (chart_slots b V c).trans ((Nat.le_mul_of_pos_right _ (pow_pos b.positive 2)).trans
    (point_slots b))

include b in
theorem joint_good : (joint V W tight).Good s l n z := by
  rw [joint]
  split
  next h =>
    have u := pool b V h
    refine ⟨u.trans (Nat.le_add_right _ _),?_,Batch.raw_map ?_⟩
    · dsimp only
      rw [List.length_map]
      exact (V.charts_cap W h).trans u
    intro Z
    apply Item.joint
    have i := b.ambient
    have e := (Nat.log2_le_self _).trans i
    exact (V.interior_bound W h Z tight).trans (by gcongr)
  exact Batch.zero

end QIso.Follow.Tally

