import Quasigroup.CallCostGuide
import Quasigroup.SliceLiftPolicy

/-! A passed screen can still give a soluble image. Follow exactly the branch selected on this section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

variable {D large d} (U : Menu D large d p)

open Short Tensor Mixed Soluble.Linear
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
variable {m : ℕ} (pos : 0 < m) (size : N ≤ 2^m) (hp : p ≤ 2^m)
set_option maxHeartbeats 2650000
set_option synthInstance.maxHeartbeats 249000
set_option synthInstance.maxSize 12200
def LiveCost (h : Live U σ) (b : ℕ) :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V, ∀ tor : ∀ y : V, p • y = 0,
    ∀ pass : ∀ v, wordAct V (back π z ∘ (U.covered v).t) [0,1,2] = 0,
    ∀ quiet : ∀ i, p ≠ pn i → Quiet π z (additiveRep G V) i,
    ∀ act : ∃ i : Match pn p, ¬Quiet π z (additiveRep G V) i.val,
    Audit (h R tor pass quiet act) b

def byMenu (h : Live U σ) (bills : LiveCost U σ h (2^(112*m))) :
    Guide (plan U σ ok bound h) (2^(112*m)) := by
  letI := Adic.perm σ (ZMod p)
  intro V _ _ _ R pass
  have tor := prime_killed σ R
  by_cases s : IsSolvable (Image G V)
  · simp only [plan,dif_pos s]
    exact solubleCase ok pos size hp bound R s
  simp only [plan,dif_neg s]
  exact bills R tor (fun v => pass _ ⟨Sum.inl v,rfl⟩)
    (filtered U tor pass) ((active_iff U tor pass).mp s)

end QIso.CallCost

