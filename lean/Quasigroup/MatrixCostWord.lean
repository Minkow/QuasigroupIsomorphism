import Quasigroup.MatrixCostSeries
import Quasigroup.TrackedFlag
import Quasigroup.MatrixCostCapacity

/-! Count one small orbit as a single request. For a pair take the actual counter from the tracked tensor recursion. Coordinate sums use the same flag traversal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Gluing.Calls Tensor Mixed CallCost
attribute [local instance] Tensor.diagonal
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n b c : ℕ}
set_option maxHeartbeats 1410000
set_option synthInstance.maxHeartbeats 139000
set_option synthInstance.maxSize 9500

open Module
variable {p m k : ℕ} [Fact p.Prime] (E : Problem.Decoder.{w,v,v} p m k c)
  (link : E.Transport) (T : Problem.Track.{w,t} p m C)

def quota (p m : ℕ) := (max 1 m)^2*p^(8*m)

theorem quota_pos (p m : ℕ) [Fact p.Prime] : 1 ≤ quota p m := by
  have hp := (Fact.out : p.Prime).pos
  unfold quota
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

def letter (z : Word p m C M) : Meter (z.tracked E link T) (quota p m) := by
  cases z with
  | short size =>
    intro J _ _ x π inj Y _ _ _ R P w
    exact ⟨P.single w (quota_pos p m) (Embedded.small (C := C) size J x π inj Y R P w),rfl⟩
  | pair A B ha hb S =>
    apply Meter.down (s := Embedded.tracked E link T ha hb) (T := S)
    intro J _ _ x π inj Y _ _ _ R P w
    exact ⟨Embedded.trackedRun E link T ha hb x π inj R P w,rfl⟩

def coordinates (z : WordSum p m C M) : Grid (z.trackedSeries E link T) (quota p m) := by
  intro j e
  letI := Section.layerAct (Coordinates.invariant z.space C (j+1)) (Coordinates.invariant z.space C j)
  exact (letter E link T (z.word ⟨j,e⟩)).down (Coordinates.piece z.space ⟨j,e⟩)

def rows (z : WordSum p m C M) : Meter (z.tracked E link T) (z.count*quota p m) :=
  (materialize _ (coordinates E link T z)).down z.relation

variable (F : TensorFlag p m C M n) {a : ℕ}
    (few : ∀ j (h : j < n), letI := Section.layerAct (F.stable (j+1)) (F.stable j)
      (F.words j h).count ≤ a)

def grid : Grid (F.trackedSeries E link T) (a*quota p m) := by
  intro j h
  letI := Section.layerAct (F.stable (j+1)) (F.stable j)
  exact (rows E link T (F.words j h)).widen (Nat.mul_le_mul_right _ (few j h))

def flag : Meter (F.trackedSeries E link T).embedded (n*(a*quota p m)) :=
  materialize _ (grid E link T F few)

end QIso.MatrixCost

