import Quasigroup.WideAxisTest

/-! Remove the duplicate matrix before bounding the order. The retained product accounts for the new axis only once, even if the visible action also uses that whole axis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideAxis
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
open AxisLift
variable {H : Type u} [Group H] [Finite H] (v : Axis.{u})
    (p : WideBoard.Model H l n c ε) (π : G →* H) (ρ : G →* AddAut v.V)
    (inj : Function.Injective (π.prod ρ))

abbrev Joint := (enlarged v p π ρ).joint

def project : (Joint v p π ρ) →* H × (space (v::l)).T :=
  (π.prodMap (MonoidHom.id _)).comp (Joint v p π ρ).subtype

theorem prescribed (x : Joint v p π ρ) : ρ x.val.1 = x.val.2.2 := x.property.2

include inj in
theorem injective : Function.Injective (project v p π ρ) := by
  intro x y e
  have h : (π x.val.1,x.val.2) = (π y.val.1,y.val.2) := e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  refine Subtype.ext (Prod.ext (inj (Prod.ext h₁ ?_)) h₂)
  exact (prescribed v p π ρ x).trans ((congrArg Prod.snd h₂).trans (prescribed v p π ρ y).symm)

variable (small : bits H ≤ (Real.logb 2 n + 1)*Real.logb 2 n)
    (room : Carry.volume (v::l) ≤ 2*Real.logb 2 n)

include inj small room in
theorem size : bits (Joint v p π ρ) ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n := by
  have b := (bits_mono _ (injective v p π ρ inj)).trans_eq prod_bits
  exact b.trans (by nlinarith [space_bits (v::l),volume_nonneg (v::l)])

end QIso.WideAxis

