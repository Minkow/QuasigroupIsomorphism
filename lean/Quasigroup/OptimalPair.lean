import Quasigroup.Convolution

/-! An optimal pair with the signs as in the manuscript. Its marginal
laws control all conditional comparisons after arbitrary row exchanges. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Prob
open Law
variable {Ω Δ Λ A B G : Type*} [Fintype Ω] [Fintype Δ] [Fintype Λ]
    [AddCommGroup G] [Fintype G]

structure Optimal (P Q : Prob G) (τ : Law Λ) (N : Λ → G) (β : ℝ) : Prop where
  left : P.p ∈ face (Set.range N)
  right : Q.reflect.p ∈ face (Set.range N)
  least : IsMinOn (objective (τ.dist N) β) (face (Set.range N) ×ˢ face (Set.range N))
    (P.p,Q.reflect.p)

theorem optimal_exists (τ : Law Λ) (N : Λ → G) (β : ℝ) :
    ∃ P Q, Optimal P Q τ N β := by
  obtain ⟨M⟩ := τ.minimum N β
  let P : Prob G := ⟨M.p,M.hp.1⟩
  let Q : Prob G := ⟨M.q,M.hq.1⟩
  refine ⟨P,Q.reflect,M.hp,?_,?_⟩
  · rw [reflect_twice]; exact M.hq
  · rw [reflect_twice]; exact M.least

namespace Optimal
variable {P Q : Prob G} {τ : Law Λ} {N : Λ → G} {β : ℝ} (o : Optimal P Q τ N β)
  {μ : Law Ω} {ν : Law Δ} {X : Ω → G} {Y : Δ → G}

theorem best (hX : ofVar μ X = P) (hY : ofVar ν Y = Q)
    (o : Optimal P Q τ N β) : μ.IsBest ν τ X (-Y) N β := by
  have h := o.least
  rw [← hX,← hY,reflect_of] at h
  exact h

include o

theorem first (hb : 0 ≤ β) :
    P.gap Q + β * P.distance (ofVar τ N) ≤ (1+2*β)*τ.dR τ N N := by
  have h := (o.best (realize_of P) (realize_of Q)).first hb
  rw [neg_neg, ← gap_of,← distance_of,realize_of,realize_of] at h
  exact h

theorem given (hX : ofVar μ X = P) (hY : ofVar ν Y = Q)
    (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) :
    μ.score ν τ X Y N false true β ≤
    (μ.given Z a).score (ν.given T b) τ
      (fun i => X i.val) (fun j => Y j.val) N false true β := by
  have hl := o.left
  have hr := o.right
  rw [← hX] at hl
  rw [← hY,reflect_of] at hr
  have h := o.best hX hY
  have hx (i : Block Z a) : X i.val ∈ Set.range N := by
    by_contra hn
    exact (μ.dist_pos X i.val).ne' (hl.2 _ hn)
  have hy (j : Block T b) : -Y j.val ∈ Set.range N := by
    by_contra hn
    exact (ν.dist_pos (-Y) j.val).ne' (hr.2 _ hn)
  have e := h.compete (ρ := μ.given Z a) (ζ := ν.given T b)
    (A := fun i => X i.val) (B := fun j => Y j.val) hx hy
  rwa [neg_neg] at e

theorem exchange (s : Bool)
    (hX : ofVar μ X = if s then Q else P)
    (hY : ofVar ν Y = if s then P else Q)
    (Z : Ω → A) (T : Δ → B) (a : Ω) (b : Δ) :
    μ.score ν τ X Y N s (!s) β ≤
    (μ.given Z a).score (ν.given T b) τ
      (fun i => X i.val) (fun j => Y j.val) N s (!s) β := by
  cases s
  · exact o.given hX hY Z T a b
  · rw [score_swap,score_swap (μ.given _ _)]
    exact o.given hY hX T Z b a

end Optimal
end QIso.Entropy.Prob
