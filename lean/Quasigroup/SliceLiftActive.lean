import Quasigroup.SliceLiftOriginal

/-! Interface for the remaining defining-characteristic cases. Its action hypotheses refer solely to the actual derived subgroups in the original group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover Tensor
namespace Chart
variable [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Chart π pn a b)
    (large : 256*(b+1)^3 < a) [Fact p.Prime]
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 164000

open Short Gluing
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
def Active (p : ℕ) [Fact p.Prime] :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    Section G (I → ZMod p) V → (∀ y : V, p • y = 0) →
    (∀ s : Fin 3 → Match pn p, wordAct V (v.family large s) [0,1,2] = 0) →
    (∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker) →
    (∃ i : Match pn p, ¬component π a i.val ≤ (additiveRep G V).ker) → Calls.Solver G V

def prepared (h : v.Active large σ p) : Adic.Prepared σ p a :=
  plan (v.recipe large p) σ ok bound (by
    intro V _ _ _ R tor pass quiet act
    have e (i : ι) := intrinsic v.full v.central_perfect v.onto_roof (additiveRep G V)
      (v.axis_perfect i)
    apply h R tor pass (fun i r => (e i).mp (quiet i r))
    exact act.imp fun i a => mt (e i.val).mpr a)

def no_rows (missing : ∀ i, p ≠ pn i) : v.Active large σ p := by
  intro _ _ _ _ _ _ _ _ act
  exact False.elim (act.elim fun i _ => missing i.val i.property.symm)

end Chart

end QIso.SliceLift

