import Quasigroup.CutSolver
import Quasigroup.PrimePlan

/-! Move tests from a fixed subgroup to the ambient action. Return
one procedure that works on every subsequent subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Adic
open Short
universe u
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {a d M p : ℕ}

open Tensor Gluing.Calls
variable {σ : G →* Equiv.Perm I} {b : ℕ}

structure Restriction (σ : G →* Equiv.Perm I) (p a b : ℕ) where
  H : Subgroup G
  test : G → Bool
  hit : ∀ g, test g = true ↔ g ∈ H
  bound : H.index ≤ b
  localPlan : Prepared (σ.comp H.subtype) p a

namespace Restriction
variable (r : Restriction σ p a b)
  {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def tests : Set (Fin 3 → G) := (fun s => r.H.subtype ∘ s) '' r.localPlan.tests

omit [Finite I] in
theorem valid (s : Fin 3 → G) (m : s ∈ r.tests) : Cross.Screen.{u,u} s p a := by
  obtain ⟨t,h,rfl⟩ := m
  intro V _ _ j card size ρ
  exact r.localPlan.valid t h card size (ρ.comp r.H.subtype)

def openUp : Prepared σ p a where
  tests := r.tests
  valid := r.valid
  solve := by
    letI := perm σ (ZMod p)
    letI := perm (σ.comp r.H.subtype) (ZMod p)
    intro V _ _ _ X pass
    have y : ∀ s ∈ r.localPlan.tests, wordAct V s [0,1,2] = 0 :=
      fun s h => pass _ ⟨s,h,rfl⟩
    exact afterCut r.hit ok r.bound (r.localPlan.solve (X.restrict r.H) y)

end Restriction

def bounded (G : Type u) [Group G] [Finite G] (a d M b : ℕ) :=
  ∀ (S : List G) {I : Type u} [Finite I], Nat.card I ≤ M →
    ∀ (σ : groupOf S →* Equiv.Perm I) (p : ℕ) [Fact p.Prime], p ≤ d → Restriction σ p a b

def byRestriction {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (cut : bounded G a d M b) : Policy G a d M :=
  fun S _ _ le σ p _ hp => (cut S le σ p hp).openUp (Sims.member_subtype ok (groupOf S))

end QIso.Adic
