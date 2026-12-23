import Quasigroup.PrimeCutsExplicit
import Quasigroup.PrimeCutsGrowing
import Quasigroup.PrimeCutsOrder

/-! A single theorem starting from actual matrix representations. Only the size of their common kernel is charged in addition to the original vector volume. The original group order is derived. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Separation
variable {I : Type u} [Fintype I] (p : I → ℕ) [∀ i, Fact (p i).Prime]
  {V : I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)]
  [∀ i, FiniteDimensional (ZMod (p i)) (V i)]
  (ρ : ∀ i, G →* (V i ≃ₗ[ZMod (p i)] V i))

variable [Finite G] {d z L A h : ℕ} {p ρ}

theorem restriction (facts : ClassicalFacts.{u,u,u} c) (law : Multipliers.{u})
    (P : Parameters c d z L (h+L^2)) (distinct : Function.Injective p)
    (v : Nat.card (∀ i, V i) ≤ 2^(L*d))
    (old : IsSolvable (⨅ i, (ρ i).ker : Subgroup G))
    (mass : Nat.card (⨅ i, (ρ i).ker : Subgroup G) ≤ 2^(h*d^2)) :
    let D := inputs p ρ
    let A := h+L^2
    ∃ E : ∀ i, (D i).Answer (rankCut d z),
      (joint (board D E)).index ≤ 2^(2*L*d^2/z) ∧
      Function.Surjective (map D E) ∧ IsSolvable (map D E).ker ∧
      (map D E).ker.map (joint (board D E)).subtype = kernel D ∧
      Fintype.card (rows D E) ≤ L*z ∧
      (∏ i, p i ^ (∑ j, ((E i).A.T j).degree)) ≤ 2^(L*z) ∧
      (∏ i, p i ^ (∑ j, ((E i).A.T j).degree * ((E i).U j).A.width)) ≤ 2^(L*d) ∧
      Nonempty (Series (map D E) (A*d^2) (length D E (allowance A z)) (primes D)) ∧
      9^length D E (allowance A z) ≤ recursion L A z := by
  let D := inputs p ρ
  have a : volume D ≤ 2^(L*d) := (order p ρ).le.trans v
  have b : IsSolvable (start D) := by rw [common]; exact old
  have s : Nat.card (start D) ≤ 2^(h*d^2) := by rw [common]; exact mass
  have o : Nat.card G ≤ 2^((h+L^2)*d^2) := by
    rw [show (h+L^2)*d^2 = h*d^2+(L*d)*(L*d) by ring]
    exact size_bound a (dimension a) s
  exact explicit facts law P a distinct b o

end QIso.PrimeCuts

