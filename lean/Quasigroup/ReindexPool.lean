import Quasigroup.ReindexDiagonal
import Quasigroup.ReindexTest

/-! Two arbitrary scalar origins produce corresponding shortlists. The integer tests for derivatives also commute with the same change of variables. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier.Reindex
open Finset Shifts Predictor Score
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n] (E : G ≃+ H)
  {M : AddSubgroup (Form G)} {N : AddSubgroup (Form H)}
variable [Module (ZMod n) G] [Module (ZMod n) H]
variable {E} (a : Aligned E M N)
  {C : Type w} [Fintype C] (F : C → G → ℤ) (T : C → H → ℤ)
  (t : ∀ c x, T c (E x) = F c x)
  (O : Origin n M) (P : Origin n N) (b : ℕ)

include a t in
theorem survives (v : Pair n H) :
    pair E v ∈ pool F O b ↔ v ∈ pool T P b := by
  rw [belongs,belongs,eligible a]
  apply and_congr_right
  intro _
  exact exists_congr fun c => by
    rw [same E (F c) (T c) (t c) (pair E v).1 v.1 (fun _ => rfl)]

def pull (E : G ≃+ H) (ξ : Dual H) := ξ.compAddMonoidHom E.toAddMonoidHom

omit [Fintype G] [Fintype H] in
theorem row_at (ξ : Dual H) (x : G) :
    row n (pull E ξ) x = row n ξ (E x) := by
  apply primitive_inj
  rw [eval_row,eval_row]
  rfl

include t in
theorem direction (x : G) (ξ : Dual H) :
    pull E ξ ∈ directions n F b x ↔ ξ ∈ directions n T b (E x) := by
  rw [directions,directions,one_bit,one_bit]
  refine exists_congr fun c => ?_
  have z (y) : derivative (T c) (E x) (E y) = derivative (F c) x y := by
    rw [derivative,derivative,← map_add,t,t]
  have d (y) : table (fun _ : H => (0:ZMod n)) ξ (E y) =
      table (fun _ : G => (0:ZMod n)) (pull E ξ) y := by
    rw [table,table,row_at]
  rw [same E _ _ z _ _ d]

end QIso.Fourier.Reindex

