import Quasigroup.AxisLetterSame
import Quasigroup.AxisLetterMark

/-! Every marked menu test is covered at the same exponent. This includes a menu with no matching label. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

open AxisFrame AxisPlace AxisHold AxisScreen
variable {n δ r b₀ : ℕ} (many : ∀ j, 3*n ≤ 4*(D j).m)
    (amp : ∀ j, Ample n (pn j) δ r b₀)
    (room : Room δ a r) (fitK : 6*δ ≤ 12*b₀*r)

include many amp room fitK
theorem other (i : Rest pn p) :
    Covered ((AxisWitness.menu D large d p).test (.inr i)) p δ a (10812*b₀) := by
  rw [AxisWitness.other_tests]
  let R := D i.val
  haveI : Fact (pn i.val).Prime := ⟨d.primes i.val⟩
  letI : DecidableEq (Fin R.m) := fun _ _ => Classical.propDecidable _
  have sz : Fintype.card (Sigma (J (Fin R.m))) = 4*R.m := by
    simp [Fintype.card_sigma,J,Four,Nat.mul_comm]
  have m : n ≤ Fintype.card (Sigma (J (Fin R.m))) := by
    rw [sz]
    have : 3*n ≤ 4*R.m := many _
    omega
  exact marked (send π z i.val) (localMap π z i.val) R.f (local_sur π z d.full d.perfect _)
    (d.pg _) (AxisWitness.atAxis D d i) i.property m (amp _) room fitK

theorem menu (t : Fin 3 → G) (ht : t ∈ (AxisWitness.menu D large d p).tests) :
    Covered t p δ a (10812*b₀) := by
  obtain ⟨v,rfl⟩ := ht
  cases v with
  | inl m =>
    exact same D large (SliceLift.index m) d many amp room fitK
      (fun i => (m i).property) ((AxisWitness.menu D large d p).covered m)
  | inr i => exact other D large d many amp room fitK i

end QIso.AxisLetter

