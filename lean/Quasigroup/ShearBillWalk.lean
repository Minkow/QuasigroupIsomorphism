import Quasigroup.ShearBillDocket
import Quasigroup.MaskMeterWalk

/-! Read variable-length digit logs across a measured orbit walk. The next block receives the actual output subgroup of the previous one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearBill
open DigitTrace LiftMeter Shifts Short Glue Schreier
universe u v w z
variable {G : Type u} [Group G] {n m : ℕ} {l : Prices}
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 14500

open Soluble MaskMeter
variable {X : Type v} {k : ℕ} (f : Routine G X) (bill : ∀ u S U, Docket l k (f u S U).leaves)

def sequence : ∀ s U, Docket l k (Soluble.sequence f s U).leaves
  | _, [] => by rw [Soluble.sequence]; exact Docket.empty _ _ 0
  | none, _::_ => by rw [Soluble.sequence]; exact Docket.empty _ _ 0
  | some (u,T), V::Vs => by
    rw [Soluble.sequence]
    exact (bill u T V).add (sequence (f u T V).state Vs)

def split (u : G) (B : Soluble.Plan G X) : Docket l k (Soluble.divide f u B).leaves := by
  simp only [Soluble.divide,Soluble.gather,List.map_map,Function.comp_def]
  exact Docket.sum B.reps _ (fun t => sequence f bill (some (u*t,B.ker)) B.parts)

variable [MulAction G X] [DecidableEq X]
    (call : G → List G → X → State G × ℕ)
    (read : ∀ u S x, Docket l k (call u S x).2) (member : G → List G → Bool)

def walk : ∀ i u S U, Docket l k (MaskMeter.walk call member i u S U).leaves
  | 0, _, _, _ => Docket.empty _ _ 0
  | i+1, u, S, U => by
    rw [MaskMeter.walk]
    unfold economical
    dsimp only
    by_cases e : 1 < U.toFinset.card
    · rw [if_pos e]
      exact split (MaskMeter.walk call member i) (walk i) u _
    rw [if_neg e]
    cases U with
    | nil => exact Docket.empty _ _ 0
    | cons x _ => exact read u (select member S) x

end QIso.ShearBill

