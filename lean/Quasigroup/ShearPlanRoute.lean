import Quasigroup.ShearPlanStage
import Quasigroup.ShearPlanChain

/-! Supply the actual reverse operation for the flag kernel. The route and its data share a single filtered series. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
open Carry Wiring Shifts Short Schreier FlagShear Board Adic
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d a M c : ℕ}
set_option maxHeartbeats 1100000
variable (F : Filtration A ρ h) [Finite G] (sq : Squarefree n)
    (multiple : ∀ i, (A i).p ∣ n)

variable [Fintype I] (b : Board G)
  {J : Type z} {B : J → Axis.{w}} {π : G →* Changes B}
  (onto : Function.Surjective π) (e : π.ker = F.level 1)
  (pol : Policy G a d M) (small : Nat.card G ≤ 2^a)
  (bound : n ≤ d) (few : n ≤ 2^c)
  (span : extent n b ^ (8^(Nat.clog 2 h)) ≤ M)

def reverse : (stage F sq multiple b onto e).route.need :=
  moveData b e (F.route sq multiple b)
    (supply pol F.check_ok small _
      (chain F sq multiple bound few _ (Nat.le_pow_clog (by decide) _)).val b b.first span)

omit [Finite G] in
theorem budget {j u : ℕ} {b : Board G}
    (initial : extent n b ≤ 2^j) (cap : j * (2*(h+1))^3 ≤ u) (room : 2^u ≤ M) :
    extent n b ^ (8^Nat.clog 2 h) ≤ M := by
  refine (Nat.pow_le_pow_left initial _).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left _ (Filtration.power_height h)).trans cap)).trans room

end QIso.ShearPlan

