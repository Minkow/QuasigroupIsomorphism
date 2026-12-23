import Quasigroup.AgendaEvent

/-! Every proper unfinished configuration has a transition. In particular, the geometric theorem is applied to the generated subtable with the original input scale. -/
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

def Moving (n z : ℕ) (C : Config P) := ∃ D k, Nonempty (Event n z C D k)

theorem Event.moves (e : Event n z C D k) : Moving n z C :=
  ⟨D,k,⟨e⟩⟩

theorem Chart.moves (b : Setup α n z s) (W : Chart p n z) (L : List (Page H)) :
    Moving n z (pos H (p::L)) := by
  rcases W.U.partition (valid W.r) b.ready.largeZ with ⟨x,y,v⟩|small
  · exact (Event.pair p L W x y v).moves
  exact (Event.joint p L W small).moves

theorem geometric (b : Setup α n z s) (L : List (Page H)) (ne : p.mark.Nonempty)
    (big : Real.logb 2 n / z ≤ Real.logb 2 p.mark.card) :
    Moving n z (pos H (p::L)) := by
  have many := card_pos.mpr ne
  rw [← H.exact_count p.mark] at many big
  obtain r|⟨slow,g|j⟩ := (H.scope p.mark).alternatives (H.localMark p.mark) b.ready
    ((H.local_card _).trans b.ambient) many big
  · obtain ⟨T,t⟩ := r
    exact (Event.rapid p L T t).moves
  · obtain ⟨F,c,l,_,_,_,u⟩ := g
    exact (Event.gap p L ⟨slow,F,c,l,u⟩).moves
  obtain ⟨U,_,gain,space,prime,_,u⟩ := j
  exact (show Chart p n z from ⟨slow,U,gain,space,prime,u⟩).moves b L

theorem progress (b : Setup α n z s) (h : C.Proper s) (waiting : ¬ C.Clear) :
    Moving n z C := by
  obtain ⟨H,_|⟨p,L⟩⟩ := C
  · exact (Event.start H (fun e => waiting ⟨rfl,e⟩)).moves
  rcases le_or_gt p.radius (2*(H.level-p.entry)) with half|no
  · exact (Event.pop p L half).moves
  have ne := Config.Proper.waiting (H := H) (L := L) (p := p) h no
  rcases lt_or_ge (Real.logb 2 p.mark.card) (Real.logb 2 n / z) with t|t
  · obtain ⟨i,e⟩ := ne
    exact (Event.single p L i e t.le).moves
  exact geometric b L ne t

end QIso.Agenda

