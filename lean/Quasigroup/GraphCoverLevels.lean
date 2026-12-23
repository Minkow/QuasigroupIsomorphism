import Quasigroup.GraphCoverPass

/-! The trace records exactly one density per arity, including the initial table and the arity-zero endpoint. The number of centers never changes its length. -/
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

def levels : {s : Shape.{u}} → Plan s → (Cell s → Prop) → List ℝ
  | _, .empty, P => [density P]
  | _, .step M q, P => density P :: levels q (residual P M)

theorem levels_length (q : Plan s) (P : Cell s → Prop) :
    (levels q P).length = s.length+1 := by
  induction q with
  | empty => rfl
  | step M q ih => rw [levels,List.length_cons,ih,List.length_cons]

theorem endpoint (q : Plan s) (P : Cell s → Prop) :
    density (q.finalSet P) ∈ levels q P := by
  induction q with
  | empty => exact List.mem_cons_self
  | step M q ih =>
    rw [Plan.finalSet,levels]
    exact List.mem_cons_of_mem _ (ih _)

theorem initial (P : Cell s → Prop) :
    density P ≤ (cut W T:ℝ)^s.length * (density P+s.length*rho d) :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (by unfold rho; positivity))) (le_mul_of_one_le_left
      (add_nonneg (mass P) (by unfold rho; positivity)) (one_le_pow₀ (positive W T)))

end QIso.GraphCover

