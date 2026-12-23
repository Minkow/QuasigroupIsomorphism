import Quasigroup.GraphCoverDescent
import Quasigroup.GraphCoverReserve

/-! Every sparse source satisfying the no-exit premises is covered. Every admissible move carries the chart list, lengths and the cover to its actual target. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)

structure Covered (M : Plan s) (P : Cell s → Prop) (T d : ℕ) : Prop where
  cost : M.names.length ≤ s.length*capacity T
  stages : (levels M P).length = s.length+1
  sparse : ∀ δ ∈ levels M P, δ ≤ dyadic (retained d)
  covers : M.Covers P

variable {D : J → Move s t → Prop} {P : Cell s → Prop}
  {M : Plan s} {N : J → Plan t}
  (a : Trace H D P M N W T d η)
include a

theorem finish (h : Costs T d η) (w : W ≤ T) (v : Reserve d) (l : s.length ≤ T)
    (small : density P ≤ dyadic (finalBits d)) :
    Covered M P T d := by
  have u := remains h w v l small
  refine ⟨Plan.count M a.amount,levels_length _ _,fun _ z => (a.each _ z).trans u,?_⟩
  apply (Plan.iff_final M P).mpr
  intro e
  have k := (a.each _ (endpoint M P)).trans u
  rw [Plan.endpoint _ e] at k
  have b := k.trans (anti v.1)
  norm_num [dyadic] at b

theorem carry (h : M.Covers P) (j : J) (m : j ∈ H) (e : Move s t) (z : D j e)
    {Q : Cell t → Prop} (same : ∀ x, Q (e.act x) ↔ P x) : (N j).Covers Q := by
  intro y v
  obtain ⟨x,rfl⟩ := e.act.surjective y
  obtain ⟨g,u,c⟩ := h x ((same x).mp v)
  refine ⟨e.send g,(a.sent j m e z).mem_iff.mp (List.mem_map.mpr ⟨_,u,rfl⟩),?_⟩
  rw [Chart.hit,e.read,e.write]
  exact congrArg e.act c

end QIso.GraphCover

