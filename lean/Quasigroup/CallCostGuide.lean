import Quasigroup.CallCostOuter
import Quasigroup.CallCostScale
import Quasigroup.SolublePolicy

/-! Bind a charge to the prescribed prime solver, with the precise tests that its callers must pass. Track the standard soluble-image procedure as well. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Tensor Gluing.Calls Short Adic
universe u v w
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {p a b N t : ℕ} {σ : G →* Equiv.Perm I}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 191000
set_option synthInstance.maxSize 10100

def Guide (q : Adic.Prepared σ p a) (b : ℕ) :=
  letI := perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V,
    ∀ pass : ∀ s ∈ q.tests, wordAct V s [0,1,2] = 0,
    Audit (q.solve R pass) b

def liftGuide (r : Adic.Restriction σ p a N) (g : Guide r.localPlan b) :
    Guide (r.openUp ok) (N*b) := by
  letI := perm σ (ZMod p)
  letI := perm (σ.comp r.H.subtype) (ZMod p)
  intro V _ _ _ X pass
  have y : ∀ s ∈ r.localPlan.tests, wordAct V s [0,1,2] = 0 :=
    fun s h => pass _ ⟨s,h,rfl⟩
  exact firstCut r.hit ok r.bound (g (X.restrict r.H) y)

open Mixed Soluble.Linear
variable [Fact p.Prime] (pos : 0 < t) (size : N ≤ 2^t) (hp : p ≤ 2^t)
    (small : Nat.card I ≤ N)

def solubleCase {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V]
    (R : letI := perm σ (ZMod p); Section G (I → ZMod p) V)
    (s : IsSolvable (Image G V)) :
    letI := perm σ (ZMod p)
    Audit (affine (prime_killed σ R) ((permutation σ (ZMod p) small).section_of R) s ok)
      (2^(112*t)) := by
  letI := perm σ (ZMod p)
  apply widen (easy ok (prime_killed σ R) ((permutation σ (ZMod p) small).section_of R) s)
  exact (poly pos size ((AxisSteps.slot_count σ small hp R).trans (slots_le size))).trans
    (Nat.pow_le_pow_right (by decide) (by omega))

def solubleGuide (s : IsSolvable σ.range) :
    Guide (Mixed.prepared ok σ small s p a) (2^(112*t)) := by
  letI := perm σ (ZMod p)
  intro V _ _ _ R _
  exact solubleCase ok pos size hp small R (section_soluble σ s R)

end QIso.CallCost

