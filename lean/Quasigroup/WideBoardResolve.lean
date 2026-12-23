import Quasigroup.WideBoardBranch

/-! Build the coset reply and the invoice by reading two columns of a shared list. Every representative is charged, including those that yield no solution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤) (w : NameBoard.Ready n c ε)
    (count : Nat.card α ≤ n+n^2) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ KnownBoard.allowance n c ε)
    (len : V.length ≤ n+n^2) (few : S.length ≤ 6*costLog n^2)
set_option maxHeartbeats 5100000
open Isolation
variable (W : Board D.joint) (bs : W.degree ≤ NameBoard.limit n ε)
    (q : Tour (subgroup D law) (subgroup D law).index)

variable (extra : ℕ) (paid : (extra:ℝ) ≤ (((6*costLog n^2:ℕ):ℝ)+1)*fee n c ε)

include mass paid in
theorem prepaid :
    ((extra + (1 + ((answers D law V ok w count room size W bs q).map Prod.snd).sum):ℕ):ℝ)
      ≤ KnownBoard.cost n c ε := by
  let f := fun r => branch D law V ok w count room size W bs q r
  have h : (q.reps.length : ℝ) ≤ (2:ℝ)^KnownBoard.exponent n ε :=
    (Nat.cast_le.mpr q.few).trans (KnownBoard.branches w.core D law mass)
  have y := sum_cost q.reps (fun r => (f r).weight) (fun r => (f r).paid)
  rw [amounts,Nat.cast_add,Nat.cast_add,Nat.cast_one]
  exact (add_le_add paid (add_le_add le_rfl
    (y.trans (mul_le_mul_of_nonneg_right h (by unfold fee; positivity))))).trans
      (AxisLift.invoice w.core)

def resolve : Output W.Match n c ε := by
  let L := answers D law V ok w count room size W bs q
  let state := Soluble.shrink (member D V) (Records.join (L.map Prod.fst))
  let f := fun r => (branch D law V ok w count room size W bs q r).answer
  have eq : state = (Isolation.answer W f q (yes D V ok)).val := by
    unfold state L
    rw [states]
    rfl
  refine ⟨state,extra + (1 + (L.map Prod.snd).sum),?_,?_,
    prepaid D law V ok w count room size mass W bs q extra paid⟩
  · rw [eq]
    exact (Isolation.answer W f q (yes D V ok)).property
  intro x T e
  rw [eq] at e
  exact Isolation.output_length W f q (yes D V ok) (group_order D w.core.big size) e

end QIso.WideBoard

