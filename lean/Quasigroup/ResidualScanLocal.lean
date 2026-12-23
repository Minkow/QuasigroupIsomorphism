import Quasigroup.ResidualScanDispatch

/-! The remaining interface is only for non-soluble position images arising from the new projection. The high-rank rows, their alignment, and the soluble kernel are consequences of separation. -/
noncomputable section
set_option autoImplicit false
namespace QIso.ResidualScan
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

def Hard (D : I → Input G) (d z L m b N : ℕ) :=
  ∀ {K : Type u} [Group K] [Finite K] (f : K →* G), Function.Injective f →
    ∀ Z : QuotientScan.Result K, Separated (restrict D f) Z d z L →
    ∀ member : Z.J → List Z.J → Bool, (∀ g T, member g T = true ↔ g ∈ groupOf T) →
      Nat.card Z.J ≤ 2^b →
    ∀ {X : Type u} [Finite X], Nat.card X ≤ N →
    ∀ (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime], p ≤ m →
      ¬IsSolvable τ.range → Adic.Prepared τ p b

def allPoints (X : Type u) [Finite X] : Deck X := by
  classical
  letI := Fintype.ofFinite X
  exact Deck.ofList Finset.univ.toList (fun x => by simp)

def reference (d z L m b N : ℕ) : Hard D d z L m b N :=
  by
    intro _ _ _ _ _ _ _ _ hit _ _ _ _ τ p _ _ _
    exact Adic.unlimited hit τ p b

variable (h : Hard D d z L m (B*d^2) N)

def localPlan {K : Type u} [Group K] [Finite K] (f : K →* G) (inj : Function.Injective f)
    (Z : QuotientScan.Result K) (w : Separated (restrict D f) Z d z L)
    {member : Z.J → List Z.J → Bool} (good : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    {X : Type u} [Finite X] (O : Deck X) (le : Nat.card X ≤ N)
    (τ : Z.J →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m) :
    Adic.Prepared τ p (B*d^2) := by
  have cap := (Nat.card_le_card_of_injective _ Z.J.subtype_injective).trans
    ((degree _ inj).trans size)
  exact dispatch τ good cap O le (h f inj Z w member good cap le τ p small)

end QIso.ResidualScan

