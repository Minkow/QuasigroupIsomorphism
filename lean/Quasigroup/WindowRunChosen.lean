import Quasigroup.WindowRunBest
import Quasigroup.WindowRunTrials

/-! The finite list implementation minimizes price and, subject to that, maximizes cardinality over exactly the mathematical trial family. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000
open Entropy Entropy.Window
variable [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G] [NeZero p]
  {W : Window G} {X : Ω → G} {T : Input Ω G p r}
  {hP : ∀ x : G, p • x = 0}
  {C D E : Finset G}

namespace Models
variable (m : Models T W X hP)
include m
variable [Fintype G] (Q : W.Selection X r)

theorem chosen (hc : W.length r ↑C) :
    Q.region.Chosen (W.options X r ↑C) ↑(T.step C) := by
  have a := Q.large
  have b := Q.room
  have hx := Q.letters.short
  have link := m.trials hx b hc
  have hit (d) (hd : d ∈ T.options C) : (↑d : Set G) ∈ W.options X r ↑C :=
    (link _).mpr ⟨d,hd,rfl⟩
  have all (d) (hd : d ∈ T.options C) : W.length r ↑d := (option_iff.mp (hit d hd)).hull.ok
  obtain ⟨inside,low⟩ := m.best hx (by omega) (by omega) hc _ all
  refine ⟨?_,?_,?_⟩
  · rw [Input.step]
    rcases List.mem_cons.mp inside with e|h
    · rw [e]
      exact option_iff.mpr (Trial.base hc)
    exact hit _ h
  · intro d hd
    obtain ⟨e,he,rfl⟩ := (link _).mp hd
    exact (low _ (List.mem_cons_of_mem _ he)).1
  intro d hd tie
  obtain ⟨e,he,rfl⟩ := (link _).mp hd
  change (↑e : Set G).ncard ≤ (↑(T.step C) : Set G).ncard
  rw [Set.ncard_coe_finset,Set.ncard_coe_finset]
  exact (low _ (List.mem_cons_of_mem _ he)).2 tie

end Models

end QIso.WindowRun

