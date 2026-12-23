import Quasigroup.LayerBillInstance

/-! Expose the two limits used throughout the digit traversal. The first bounds the mixed charge per digit. The second bounds internal work per matrix request. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open CallCost MatrixCost
universe u v
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
  {p a m N : ℕ} {σ : G →* Equiv.Perm I}

structure Prices where
  mixed : ℕ
  matrix : ℕ

structure Priced (q : Adic.Prepared σ p a) (r : Prices) where
  base : Guide q r.mixed
  detail : LayerBill.Read base r.matrix

def PricedPolicy (pol : Adic.Policy G a m N) (r : Prices) :=
  ∀ (L : List G) {X : Type u} [Finite X] (le : Nat.card X ≤ N)
    (τ : Short.groupOf L →* Equiv.Perm X) (p : ℕ) [Fact p.Prime] (small : p ≤ m),
    Priced (pol L le τ p small) r

def attachFees {pol : Adic.Policy G a m N} {b c : ℕ}
    (guide : PolicyGuide pol b) (fee : LayerBill.PerDigit guide c) :
    PricedPolicy pol ⟨b,c⟩ :=
  fun L _ _ le τ p _ small => ⟨guide L le τ p small,fee L le τ p small⟩

def flatBill {I : Type v} (L : List I) (f : I → List ℕ) {b : ℕ}
    (g : ∀ i, Bill (f i).sum b) : Bill (L.flatMap f).sum b := by
  induction L with
  | nil => exact Bill.empty _ _
  | cons x L ih =>
    rw [List.flatMap_cons,List.sum_append]
    exact (g x).add ih

end QIso.DigitTrace

