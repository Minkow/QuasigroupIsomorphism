import Quasigroup.WindowRunRanking

/-! The accumulator starts at the base. This also deals with an empty list and arbitrary multiplicities of the same request. -/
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
variable (hx : W.Fits X 1) (cap : 2+r ≤ W.radius) (hr : 2*r ≤ W.radius)
include hx cap hr

theorem best (hc : W.length r ↑C) (L : List (Finset G))
    (ok : ∀ d ∈ L, W.length r ↑d) :
    T.best C L ∈ C::L ∧ ∀ d ∈ C::L, Better W X (T.best C L) d := by
  induction L generalizing C with
  | nil =>
    refine ⟨List.mem_cons_self,fun d hd => ?_⟩
    obtain rfl := List.mem_singleton.mp hd
    exact Better.refl _ _ _
  | cons D L ih =>
    let Y := if T.prefer C D then C else D
    obtain ⟨choice,fy,j,k⟩ := m.duel hx cap hr hc (ok D List.mem_cons_self)
    obtain ⟨v,cmp⟩ := ih fy (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    rw [Input.best]
    constructor
    · rcases List.mem_cons.mp v with e|e
      · rw [e]
        rcases choice with h|h
        · exact List.mem_cons.mpr (Or.inl h)
        · rw [h]
          exact List.mem_cons_of_mem _ List.mem_cons_self
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    intro d h
    have win : Better W X (T.best Y L) Y := cmp _ List.mem_cons_self
    rcases List.mem_cons.mp h with rfl|h
    · exact win.trans j
    rcases List.mem_cons.mp h with rfl|h
    · exact win.trans k
    exact cmp _ (List.mem_cons_of_mem _ h)

end Models

end QIso.WindowRun

