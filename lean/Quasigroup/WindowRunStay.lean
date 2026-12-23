import Quasigroup.WindowRunChosen

/-! The least trial need not be unique. Its score and the replacement by the visible part of an intersection suffice for containment. The cardinality tie rule forces a strict move below the canonical code. -/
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
variable {A : Set G} (ha : W.Canonical X r A)
open Entropy.Window.Selection
include Q ha

theorem inside (hc : W.length r ↑C) (sub : (↑C : Set G) ⊆ A) :
    W.length r ↑(T.step C) ∧ (↑C : Set G) ⊆ ↑(T.step C) ∧ (↑(T.step C) : Set G) ⊆ A := by
  have ch := m.chosen Q hc
  have h := (option_iff.mp ch.1).hull
  refine ⟨h.ok,h.base,Q.region.stay ((Q.greatest A).mpr ha) ch ?_ ?_⟩
  · intro D hd
    exact (Selection.mem _ _ _).mpr (option_iff.mp hd).hull.ok
  intro D hd
  obtain ⟨E,e,t⟩ := Q.replace_inter ha.1.1 sub (option_iff.mp hd)
  exact ⟨E,option_iff.mpr e,t⟩

theorem unique_fixed (L : ℕ) (hL : p ≤ 2^L) (small : (L:ℝ) ≤ 5*(r:ℝ)/32)
    (hc : W.length r ↑C) (sub : (↑C : Set G) ⊆ A)
    (e : ↑(T.step C) = (↑C : Set G)) : (↑C : Set G) = A := by
  by_contra ne
  have ch := m.chosen Q hc
  rw [e] at ch
  obtain ⟨E,h,lt,cheap⟩ := Q.progress hP L hL small ha.1 hc (lt_of_le_of_ne sub ne)
  have opt := ch.2.1 E (option_iff.mpr h)
  have tie := le_antisymm cheap (show W.price X ↑C ≤ W.price X E from opt)
  exact (not_lt_of_ge (ch.2.2 E (option_iff.mpr h) tie)) (Q.region.strict lt)

end Models

end QIso.WindowRun

