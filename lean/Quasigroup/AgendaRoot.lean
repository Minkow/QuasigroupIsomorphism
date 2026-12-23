import Quasigroup.AgendaStep

/-! Start a call with all outside orbits, or pop it as soon as the frozen half-gain test has passed. -/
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

def allOutside (H : Stage P) : Finset H.Orbits := univ.erase H.root
def beginCall (H : Stage P) := pos H [Page.fresh H (allOutside H)]

theorem all_region (H : Stage P) : H.spanned (allOutside H) = univ := by
  rw [allOutside,H.erase]
  exact eq_univ_of_forall fun _ => H.contains_name (mem_univ _)

theorem root_gain (ne : H.S ≠ univ) : 1 ≤ H.gain (allOutside H) := by
  apply H.outside _ (notMem_erase _ _)
  by_contra nh
  have h := all_region H
  rw [allOutside,not_nonempty_iff_eq_empty.mp nh,H.empty] at h
  exact ne h

theorem level_bound (H : Stage P) (all : Real.logb 2 (Fintype.card α) ≤ s.d) :
    H.level ≤ s.d := (logCount_mono (card_le_univ H.S)).trans all

theorem gain_bound (H : Stage P) (A : Finset H.Orbits)
    (all : Real.logb 2 (Fintype.card α) ≤ s.d) : H.gain A ≤ s.d :=
  (sub_le_self _ (logCount_nonneg _)).trans ((logCount_mono (card_le_univ _)).trans all)

theorem empty_stack (H : Stage P) (all : Real.logb 2 (Fintype.card α) ≤ s.d) :
    (pos H []).Proper s :=
  ⟨.nil,.nil,level_bound H all⟩

theorem Step.start (all : Real.logb 2 (Fintype.card α) ≤ s.d) (ne : H.S ≠ univ) :
    Step s (pos H []) (beginCall H) 0 :=
  ⟨le_rfl,.cons .nil (Page.launch (notMem_erase _ _)) (subset_univ _),
    .start rfl (gain_bound _ _ all) (root_gain ne)
      (logCount_nonneg _) (H.mark_log _) le_rfl⟩

theorem Step.pop (h : (pos H (p::L)).Proper s) (stop : p.radius ≤ 2*(H.level-p.entry)) :
    Step s (pos H (p::L)) (pos H L) 0 :=
  ⟨le_rfl,h.nested.tail,.up stop le_rfl⟩

end QIso.Agenda

