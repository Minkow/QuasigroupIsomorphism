import Quasigroup.NumberSource

/-! One input realizes a whole independent tuple when the lower bound on nonzero image sizes reaches the number of coefficient vectors. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}
variable [DecidableEq K] {xs : List X}

def evals (B : Fin n → X →+ Y) (x : X) := fun i => B i x

def freeAt (K : Type w) [Field K] [Fintype K] [DecidableEq K] [Module K Y]
    (B : Fin n → X →+ Y) (x : X) :=
  decide (∀ c : Fin n → K, mix B c x = 0 → c = 0)

omit [Fintype X] in
theorem test_independent (x : X) :
    freeAt K B x = true ↔ LinearIndependent K (evals B x) := by
  rw [freeAt,decide_eq_true_eq,Fintype.linearIndependent_iff]
  simp only [mix_eq,evaluate,evals]
  exact ⟨fun h c e i => congrFun (h c e) i,fun h c e => funext (h c e)⟩

omit [DecidableEq Y] [DecidableEq K] in
theorem realizes (h : Strong K B R) (sz : Fintype.card K^n ≤ R+1) :
    ∃ x, LinearIndependent K (evals B x) := by
  obtain ⟨x,g⟩ := avoids (⇑(combo K B)) (fun c e => by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact sz.trans (Nat.succ_le_of_lt (h c e)))
  refine ⟨x,Fintype.linearIndependent_iff.mpr (fun c e i => ?_)⟩
  exact congrFun (g c (by rw [evaluate]; exact e)) i

theorem locate (h : Strong K B R) (sz : Fintype.card K^n ≤ R+1) (m : ∀ x, x ∈ xs) :
    ∃ x, xs.find? (freeAt K B) = some x ∧ LinearIndependent K (evals B x) := by
  cases a : xs.find? (freeAt K B) with
  | none =>
    obtain ⟨x,g⟩ := realizes h sz
    exact (List.find?_eq_none.mp a x (m x) ((test_independent x).mpr g)).elim
  | some x => exact ⟨x,rfl,(test_independent x).mp (List.find?_some a)⟩

omit [DecidableEq Y] [DecidableEq K] [Fintype K] in
theorem inject (h : Strong K B R) (hr : 1 ≤ R) : Function.Injective (combo K B) := by
  intro a b u
  apply sub_eq_zero.mp
  by_contra ne
  have e := h _ ne
  rw [map_sub,u,sub_self,zero] at e
  exact e.not_ge hr

end QIso.Numbering

