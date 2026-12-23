import Quasigroup.WindowRunScore

/-! Compare a pair only after both codes have passed the feasibility tests. The two inequalities below handle equal prices without requiring uniqueness of the best extension. -/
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

def Better (W : Window G) (X : Ω → G) (C D : Finset G) :=
  W.price X ↑C ≤ W.price X ↑D ∧ (W.price X ↑D = W.price X ↑C → D.card ≤ C.card)

omit [DecidableEq G] in
theorem Better.refl (W : Window G) (X : Ω → G) (C : Finset G) : Better W X C C :=
  ⟨le_rfl,fun _ => le_rfl⟩

omit [DecidableEq G] in
theorem Better.trans (a : Better W X C D) (b : Better W X D E) : Better W X C E := by
  refine ⟨a.1.trans b.1,fun e => ?_⟩
  have h := le_antisymm (b.1.trans_eq e) a.1
  exact (b.2 (e.trans h.symm)).trans (a.2 h)

omit [DecidableEq G] in
theorem Better.reverse (a : ¬Better W X C D) : Better W X D C := by
  by_cases h : W.price X ↑C ≤ W.price X ↑D
  · have e : W.price X ↑D = W.price X ↑C := by
      by_contra k
      exact a ⟨h,fun f => (k f).elim⟩
    exact ⟨e.le,fun _ => le_of_not_ge fun m => a ⟨h,fun _ => m⟩⟩
  exact ⟨le_of_not_ge h,fun e => (h e.le).elim⟩

namespace Models
variable (m : Models T W X hP)
variable (hx : W.Fits X 1) (cap : 2+r ≤ W.radius) (hr : 2*r ≤ W.radius)
include m hx cap hr

theorem duel (hc : W.length r ↑C) (hd : W.length r ↑D) :
    let Y := if T.prefer C D then C else D
    (Y = C ∨ Y = D) ∧ W.length r ↑Y ∧ Better W X Y C ∧ Better W X Y D := by
  dsimp only
  split
  · rename_i e
    exact ⟨.inl rfl,hc,Better.refl _ _ _,(m.prefer hx cap hr hc hd).mp e⟩
  · rename_i e
    exact ⟨.inr rfl,hd,Better.reverse (mt (m.prefer hx cap hr hc hd).mpr e),Better.refl _ _ _⟩

end Models

end QIso.WindowRun

