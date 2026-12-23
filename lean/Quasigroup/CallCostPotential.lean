import Quasigroup.CallCostSpend

/-! At any prefix, the charges already incurred plus the polynomial budget of the remaining subspace are bounded by the original budget. This removes a factor equal to the flag length. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable (F : ℕ → AddSubgroup M) (stable : ∀ j, InvariantUnder G (F j))
    (down : ∀ j, F (j+1) ≤ F j) (top : F 0 = ⊤) {e : ℕ}
    (f : ∀ j, j < e → letI := Section.layerAct (stable (j+1)) (stable j)
      Task G (Section.Layer (F (j+1)) (F j)) b)
    (P : Patch G M) (w : M) (r : Record A n b)

open Mixed
variable [Finite M] {N : ℕ}
    (cost : ∀ j (h : j < e), letI := Section.layerAct (stable (j+1)) (stable j)
      Fits (f j h) (budget N (width (Section.Layer (F (j+1)) (F j)))))

include cost

theorem residual (j : ℕ) (hj : j ≤ e) :
    (trace F stable down top f P w r j hj).charges.sum + budget N (width (F j)) ≤
      r.charges.sum + budget N (width M) := by
  induction j with
  | zero =>
    have s : width (F 0) = width M := by rw [top,width,AddSubgroup.card_top]; rfl
    rw [s]
    exact le_rfl
  | succ j ih =>
    let d := trace F stable down top f P w r j (Nat.le_of_succ_le hj)
    have h := spend (stable (j+1)) (stable j) P w (f j hj) d (fun _ a => a.2) (cost j hj)
    refine (Nat.add_le_add_right h _).trans ?_
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (split_budget N (down j)) _).trans (ih (Nat.le_of_succ_le hj))

theorem spent (bot : F e = ⊥) :
    (run F stable down top f P w r bot).charges.sum ≤
      r.charges.sum + budget N (width M) :=
  (Nat.le_add_right _ _).trans (residual F stable down top f P w r cost e le_rfl)

end QIso.CallCost

