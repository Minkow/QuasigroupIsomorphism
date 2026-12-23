import Quasigroup.AgendaChoices

/-! Seven source operations. Each index gives the entire intended child and an integer limit on the number of target choices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Agenda
open Finset Geometry
universe u v w
variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
  {P : Table α} {Q : Table β} {H K M : Stage P} {s : Stack.Scale}
  {n z a : ℕ}
variable {p : Page H} {L : List (Page H)} {C D : Config P} {f : ℝ}
open Geometry.Stage
variable {b : Setup α n z s} {k : ℕ}

def Drop.small (F : Drop p z) := p.lift F.F.smaller

inductive Event (n z : ℕ) {P : Table α} : Config P → Config P → ℕ → Type (u+1)
  | start (H : Stage P) (ne : H.S ≠ univ) :
      Event n z (pos H []) (beginCall H) 1
  | pop {H : Stage P} (p : Page H) (L : List (Page H))
      (half : p.radius ≤ 2*(H.level-p.entry)) :
      Event n z (pos H (p::L)) (pos H L) 1
  | single {H : Stage P} (p : Page H) (L : List (Page H)) (i : H.Orbits)
      (hi : i ∈ p.mark) (bill : Real.logb 2 p.mark.card ≤ Real.logb 2 n / z) :
      Event n z (pos H (p::L)) (enlarged H (p::L) {i}) p.mark.card
  | rapid {H : Stage P} (p : Page H) (L : List (Page H))
      (T : Finset (H.scope p.mark).Orbits) (r : (H.scope p.mark).Rapid z T) :
      Event n z (pos H (p::L)) (enlarged H (p::L) (p.lift T)) (p.tuples T.card)
  | gap {H : Stage P} (p : Page H) (L : List (Page H)) (F : Drop p z) :
      Event n z (pos H (p::L)) (revise p L F.small) (p.tuples F.F.args.card)
  | pair {H : Stage P} (p : Page H) (L : List (Page H)) (W : Chart p n z)
      (x y : ↥W.U.extension) (e : LargePair W.U x y) :
      Event n z (pos H (p::L)) (enlarged H (p::L) (W.both x y))
        (pairCount n z H (W.oneBlock x) (W.oneBlock y))
  | joint {H : Stage P} (p : Page H) (L : List (Page H)) (W : Chart p n z)
      (small : BoundedBlocks W.U) :
      Event n z (pos H (p::L)) (enlarged H (p::L) W.picked) (tickets n z)

theorem Drop.paid (b : Setup α n z s) (h : (pos H (p::L)).Proper s) (F : Drop p z) :
    Paid s (pos H (p::L)) (revise p L F.small) (p.tuples F.F.args.card) := by
  obtain ⟨t,j⟩ := F.F.bits
  rw [H.exact_count] at j
  apply Step.tuple
  apply Step.gap h F.clean
  · rwa [b.z_eq]
  rw [b.z_eq]
  exact j.le

theorem Event.paid (b : Setup α n z s) (h : C.Proper s) (e : Event n z C D k) :
    Paid s C D k := by
  cases e with
  | start H ne => exact (Step.start b.upper ne).unit
  | pop p L u => exact (Step.pop h u).unit
  | single p L i hi v =>
    rw [← b.d_eq,← b.z_eq] at v
    exact ⟨card_pos.mpr ⟨i,hi⟩,Step.single h b.upper v hi⟩
  | rapid p L T r => exact (Step.rapid h b.z_eq b.upper r).tuple
  | gap p L F => exact F.paid b h
  | pair p L W x y e => exact Paid.pair b h (W.pair_within x y) (W.pair e)
  | joint p L W _ => exact Paid.joint b h (W.growth.trans_eq (layoutGain W.U).symm)

end QIso.Agenda

