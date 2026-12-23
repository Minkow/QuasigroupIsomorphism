import Quasigroup.KnownBoardCharge
import Quasigroup.CarryCover

/-! The projected coset and the integer cost are bundled, so a statement about the cost always refers to the computation giving that very coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}

def Compact (n : ℕ) (s : State G) := ∀ x L, s = some (x,L) → L.length ≤ 6*costLog n^2

structure Output (P : G → Prop) (n c : ℕ) (ε : ℝ) where
  state : State G
  costSoFar : ℕ
  exactSet : (reply state).Correct P
  compact : Compact n state
  bounded : (costSoFar : ℝ) ≤ cost n c ε

theorem Compact.push {U : Type v} [Group U] {s : State G}
    (p : Compact n s) (f : G →* U) : Compact n (Sims.push f s) := by
  intro g L e
  rcases s with _|⟨x,M⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact (List.length_map _).trans_le (p x M rfl)

theorem Compact.shift {s : State G} (p : Compact n s) (x : G) :
    Compact n (Records.shift x s) := by
  intro g L e
  rcases s with _|⟨y,M⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
  exact p y M rfl

variable {U : Type v} [Group U] (f : G →* U) (onto : Function.Surjective f) (P : U → Prop)

include onto in
theorem projected {s : State G} (ok : (reply s).Correct (fun x => P (f x))) :
    (reply (Sims.push f s)).Correct P := by
  intro g
  rw [Sims.push_iff]
  symm
  constructor
  · rintro ⟨x,h,rfl⟩
    exact (ok x).mpr h
  intro h
  obtain ⟨y,rfl⟩ := onto g
  exact ⟨y,(ok y).mp h,rfl⟩

end QIso.KnownBoard

