import Quasigroup.LayerBillGuide
import Quasigroup.CallCostLive

/-! Whether to use the coordinate or tensor flag is determined on each actual section after screening. Only the latter requires a matched row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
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
set_option maxHeartbeats 4250000
set_option synthInstance.maxHeartbeats 249000
set_option synthInstance.maxSize 12200
def retarget {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {x y : Gluing.Calls.Solver G V} {l c : ℕ} (e : x = y)
    (a : Audit y l) (f : Detail a.read c) :
    Detail ((congrArg (fun s => Audit s l) e).mpr a).read c := by
  subst x
  exact f

def ReadLive {h : Live U σ} (bills : LiveCost U σ h (2^(112*m))) :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    ∀ R : Section G (I → ZMod p) V, ∀ tor : ∀ y : V, p • y = 0,
    ∀ pass : ∀ v, wordAct V (back π z ∘ (U.covered v).t) [0,1,2] = 0,
    ∀ quiet : ∀ i, p ≠ pn i → Quiet π z (additiveRep G V) i,
    ∀ act : ∃ i : Match pn p, ¬Quiet π z (additiveRep G V) i.val,
    Detail (bills R tor pass quiet act).read (2^(22*m))

def menu (h : Live U σ) (bills : LiveCost U σ h (2^(112*m))) (fee : ReadLive U σ bills) :
    Read (byMenu U σ ok bound pos size hp h bills) (2^(22*m)) := by
  letI := Adic.perm σ (ZMod p)
  intro V _ _ _ R pass
  have tor := prime_killed σ R
  by_cases s : IsSolvable (Image G V)
  · simp only [byMenu,plan,dif_pos s]
    refine retarget ?_ _ ?_
    · simp only [dif_pos s]
    exact LayerBill.quiet ok pos size hp bound R s
  simp only [byMenu,plan,dif_neg s]
  refine retarget ?_ _ ?_
  · simp only [dif_neg s]
  exact fee R tor (fun v => pass _ ⟨Sum.inl v,rfl⟩)
    (filtered U tor pass) ((active_iff U tor pass).mp s)


end QIso.LayerBill

