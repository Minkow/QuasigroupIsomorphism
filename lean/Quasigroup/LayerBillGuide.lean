import Quasigroup.LayerBillOuter
import Quasigroup.LayerBillTrivial
import Quasigroup.CallCostGuide

/-! Refine a fixed digit guide, even when a tested section has soluble image. The latter branch only needs the coefficient prime bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Tensor Gluing.Calls Short Adic
universe u v w
variable {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    {p a b c N t : ℕ} {σ : G →* Equiv.Perm I}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1890000
set_option synthInstance.maxHeartbeats 191000
set_option synthInstance.maxSize 10100


def Read {q : Adic.Prepared σ p a} (g : Guide q b) (c : ℕ) :=
  letI := perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V, ∀ pass : ∀ s ∈ q.tests, wordAct V s [0,1,2] = 0,
      Detail (g R pass).read c

def lifted (r : Adic.Restriction σ p a N) (g : Guide r.localPlan b) (fee : Read g c) :
    Read (liftGuide ok r g) c := by
  letI := perm σ (ZMod p)
  letI := perm (σ.comp r.H.subtype) (ZMod p)
  intro V _ _ _ X pass
  have y : ∀ s ∈ r.localPlan.tests, wordAct V s [0,1,2] = 0 :=
    fun s h => pass _ ⟨s,h,rfl⟩
  exact outer r.hit ok r.bound (g (X.restrict r.H) y) (fee (X.restrict r.H) y)

open Mixed Soluble.Linear
variable [Fact p.Prime] (pos : 0 < t) (size : N ≤ 2^t) (hp : p ≤ 2^t)
    (small : Nat.card I ≤ N)

def quiet {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V]
    (R : letI := perm σ (ZMod p); Section G (I → ZMod p) V)
    (s : IsSolvable (Image G V)) :
    Detail (solubleCase ok pos size hp small R s).read (2^(22*t)) := by
  letI := perm σ (ZMod p)
  intro L P w
  have e : width V ≤ 2^(2*t) := (AxisSteps.slot_count σ small hp R).trans (slots_le size)
  let y := soluble ok (prime_killed σ R) ((permutation σ (ZMod p) small).section_of R) s L P w
  exact y.widen (e.trans (Nat.pow_le_pow_right (by decide) (by omega)))

def allQuiet (s : IsSolvable σ.range) :
    Read (solubleGuide (p := p) (a := a) ok pos size hp small s) (2^(22*t)) := by
  letI := perm σ (ZMod p)
  intro V _ _ _ R _
  exact quiet ok pos size hp small R (section_soluble σ s R)

end QIso.LayerBill

