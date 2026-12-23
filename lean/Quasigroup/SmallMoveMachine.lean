import Quasigroup.SmallMoveStabilizers
import Quasigroup.SmallMoveGateExact
import Quasigroup.SmallMovePull
import Quasigroup.FinestCharacteristic
import Quasigroup.SmallMoveScale

/-! An executable construction of the first characteristic domain from the original generators, quotient action, block coordinates and bases. No primitive generators or membership oracles are inputs. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction
  Short Cut
universe u v w t
variable {W : Type v} [Group W] {I : Type t} {p d l c : ℕ} [Fact p.Prime]
    (F : Family.{u,v,t} W I p)
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

variable {G : Type v} [Group G] {X : Type w} {Y : Type*}
    [MulAction W X] [MulAction G Y]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I]
    [DecidableEq (Equiv.Perm I)] [∀ i, DecidableEq (F.Q i).X]
    [∀ i, DecidableEq (F.Q i).Marginal]
    (U : List X) (V : List Y) (m : ℕ) (S : List G) (π : G →* W)
    (h : ∀ i w, F.act w i = i ↔ w ∈ F.stab i) (order : List I)

def cap (p d l : ℕ) := p^((d.log2+1+(l+6))*d)

def machine (dim : I → ℕ) (vec : ∀ i, Fin (dim i) → (F.Q i).X) (d l q : ℕ) :=
  let B := (shortKeys V m S).map π
  let A := acquire F U m B h d
  let f := gate F order dim vec A l
  pull V m S π U f (cap p d l) q

variable [Finite G] [Finite W] [Finite Y] [Finite X] [Fintype I] {q : ℕ}
    (e : ∀ i, Module.Basis (Fin (F.Q i).a) (ZMod p) (F.Q i).X)
    (gen : groupOf S = ⊤) (onto : Function.Surjective π)
    (bg : Sims.Base (⊤ : Subgroup G) V) (bw : Sims.Base (⊤ : Subgroup W) U)
    (deg : Nat.card X + Nat.card Y ≤ m)
    (vol : ∑ i, (F.Q i).a ≤ d) (all : ∀ i, i ∈ order)
    (law : PrimitiveLaw.{u,v,v} p c)
    (cheap : needed c d ≤ l^2/2) (large : 8*d ≤ l^2/2)

include gen onto bg bw deg vol all law cheap large

omit [Finite G] in
theorem machine_gate (w : W) :
    let B := (shortKeys V m S).map π
    let A := acquire F U m B h d
    gate F order (fun i => (F.Q i).a) (fun i j => e i j) A l w = true ↔
      w ∈ bridge F l := by
  have a : groupOf ((shortKeys V m S).map π) = ⊤ := by
    rw [Sims.project,short_gen V m S bg (by omega) gen,map_top_of_surjective _ onto]
  have count : Nat.card I ≤ d := Nat.card_eq_fintype_card.trans_le (F.count vol)
  refine gate_exact F order e _ (fun i => (acquire_exact F U m _ h bw
    (by omega) a count i).1) law (fun i => ?_) (fun i => ?_) all w
  · have dim := F.dimension vol i
    exact le_trans (Nat.mul_le_mul (max_le_max (PrimeCuts.log_monotone dim) le_rfl) dim) cheap
  · exact (Nat.mul_le_mul_left _ (F.dimension vol i)).trans large

end QIso.SmallMove

