import Quasigroup.LayerBillHard
import Quasigroup.CallCostLocal

/-! The derived test uses the very quotient and subgroup selected by the original guide. Transport the complete family of admissible queries at the branch equality. -/
noncomputable section
set_option autoImplicit false
namespace QIso.LayerBill
open CallCost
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
set_option maxHeartbeats 6130000
set_option synthInstance.maxHeartbeats 283000
set_option synthInstance.maxSize 14400

variable (fee : ReadHard D (d := d) (z := z) (L := L) (m := m) (B := B) (N := N)
    (@recall) (2^(22*j)))
def localFee {K : Type u} [Group K] [Finite K] (f : K →* G) (inj : Function.Injective f)
    (Z : QuotientScan.Result K) (w : Separated (ResidualScan.restrict D f) Z d z L)
    {member : Z.J → List Z.J → Bool} (good : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    {X : Type u} [Finite X] (O : Deck X) (le : Nat.card X ≤ N)
    (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m) :
    Read (localGuide D size h pos room hp (@recall) f inj Z w good O le τ p small) (2^(22*j)) := by
  have cap := (Nat.card_le_card_of_injective _ Z.J.subtype_injective).trans
    ((degree _ inj).trans size)
  letI := Adic.perm τ (ZMod p)
  intro V _ _ _ R pass
  revert pass
  by_cases s : IsSolvable τ.range
  · simp only [localGuide,id_eq]
    intro proof
    rw [dif_pos s]
    refine transportPlan (q := localPlan D size h f inj Z w good O le τ p small) ?_
      (solubleGuide good pos room (small.trans hp) le s)
      (allQuiet good pos room (small.trans hp) le s) R proof
    simp only [localPlan,ResidualScan.dispatch]
    rw [dif_pos ((probe_ok τ good cap O).mpr s)]
  simp only [localGuide,id_eq]
  intro proof
  rw [dif_neg s]
  refine transportPlan (q := localPlan D size h f inj Z w good O le τ p small) ?_
    (recall f inj Z w member good cap le τ p small s)
    (fee f inj Z w member good cap le τ p small s) R proof
  unfold localPlan
  rw [ResidualScan.hard _ _ _ _ _ _ s]

end QIso.LayerBill

