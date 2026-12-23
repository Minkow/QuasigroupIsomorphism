import Quasigroup.CallCostLocal

/-! A digit of the supplied policy pays the first projection index once, followed by the second cut and the mixed calls already included in the local bound. -/
noncomputable section
set_option autoImplicit false
namespace QIso.CallCost
open ResidualScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts
universe u v
variable {G J : Type u} [Group G] [Group J] {I : Type u}
    (D : I → Input G) (f : J →* G)
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 950000

open Isolation QuotientScan
variable {c d z L B M : ℕ} [Finite G] [Fintype I]
set_option maxHeartbeats 1480000

variable (A : ∀ i, Deck (D i).V) (O : Deck I)
    (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (P : Parameters c d z L B)
    (distinct : Function.Injective (fun i => (D i).p))
    (old : IsSolvable (start D)) (size : Nat.card G ≤ 2^(B*d^2))
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y)
    {m : ℕ} (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
variable (H : Subgroup G) (S : List H)

variable {N : ℕ}
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1680000
variable (h : Hard D d z L m (B*d^2) N)

variable {j : ℕ} (pos : 0 < j) (room : N ≤ 2^j) (hp : m ≤ 2^j)
    (recall : HardGuide D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N) h (2^(112*j)))
set_option maxHeartbeats 3490000
set_option synthInstance.maxHeartbeats 283000
set_option synthInstance.maxSize 14400

def PolicyGuide {G : Type u} [Group G] [Finite G] {a m N : ℕ}
    (pol : Adic.Policy G a m N) (b : ℕ) :=
  ∀ (L : List G) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : groupOf L →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m),
    Guide (pol L le τ p small) b

def policyGuide :
    PolicyGuide (ResidualScan.policy D A O r law mass P distinct old size U base deg H h)
      (2^(2*L*d^2/z)*2^(112*j)) := by
  intro L₀ X _ le τ p _ small
  let Z := refresh D A O r law mass U base deg H L₀
  have w := fresh D A O r law mass P distinct old size U base deg H L₀
  have ok := Sims.decides deg (VectorChain.cutBase (VectorChain.cutBase base H) (groupOf L₀))
  let q := family D A O r law mass P distinct old size U base deg H L₀ h le τ p small
  let g : Guide q.localPlan (2^(112*j)) := by
    intro V _ act _ R pass
    letI : DistribMulAction Z.J V := act
    exact localGuide D size h pos room hp (@recall)
      (ResidualScan.inclusion H L₀) (injective H L₀) Z w
      (Sims.member_subtype ok Z.J) (allPoints X) le (τ.comp Z.J.subtype) p small R pass
  intro V _ _ _ R pass
  exact liftGuide (b := 2^(112*j)) (Sims.member_subtype (Sims.decides deg (VectorChain.cutBase base H)) (groupOf L₀))
    q (@g) R pass

end QIso.CallCost

