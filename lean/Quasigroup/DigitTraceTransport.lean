import Quasigroup.DigitTraceMeter

/-! Transport the measured comparison along the equality between residue coordinates and the Chinese remainder maps. This keeps every fee. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open LiftMeter CallCost
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n a m : ℕ} {b : Prices}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open Glue
variable [Finite G] {I : Type u} {D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}

def move {ψ : ∀ k, R →+ B k} (e : φ = ψ) (M : Meter P ψ f h n) (r : MeterLog M b) :
    MeterLog ((congrArg (fun y => Meter P y f h n) e).mpr M) b := by
  subst ψ
  exact @r

end QIso.DigitTrace

