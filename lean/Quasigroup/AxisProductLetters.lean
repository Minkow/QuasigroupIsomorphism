import Quasigroup.AxisProductDesign

/-! The three tested actions are the actions of fixed elements of the internal product. The choice of an upstairs lift for a repeated row has disappeared. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Design π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 150000

open Mixed
variable [Finite V] {J : Type t}
local notation "Aut" => (AddMonoid.End V)ˣ

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
set_option maxHeartbeats 2010000
set_option synthInstance.maxHeartbeats 190000

def sign (j : Fin 3) (i : Match pn p) : ∀ k, Covering π a k :=
  Pi.mulSingle i.val (slot d.data large i.val i.property (letter p a j))

omit [Finite V] in
include central in
theorem sign_act (t : Fin 3 → Match pn p) (j : Fin 3) (x : V) :
    letI := act d.chart central
    sign d large j (t j) • x = d.family large t j • x := by
  letI := act d.chart central
  have h := moves d.chart central (SliceLift.index t j) (d.atRow large t j) x
  unfold down at h
  rw [d.upstairs large t j] at h
  exact h

omit [Finite V] in
include central in
theorem triple (pass : ∀ t : Fin 3 → Match pn p, wordAct V (d.family large t) [0,1,2] = 0)
    (t : Fin 3 → Match pn p) :
    letI := act d.chart central
    wordAct V (fun j => sign d large j (t j)) [0,1,2] = 0 := by
  letI := act d.chart central
  apply AddMonoidHom.ext
  intro x
  change Detector.delta (sign d large 0 (t 0)) (Detector.delta (sign d large 1 (t 1))
    (Detector.delta (sign d large 2 (t 2)) x)) = 0
  simp only [Detector.delta_apply,sign_act d central large t]
  exact DFunLike.congr_fun (pass t) x

variable (d : Chart π pn a b) in
omit [Finite V] [Fact p.Prime] [IsSolvable π.ker] in
theorem silent (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)
    (i : ι) (h : p ≠ pn i) (x : Covering π a i) :
    motion d central (Pi.mulSingle i x) = 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (part (localRead π a i)) x
  exact (congrArg Prod.snd (single d central i g)).trans (MonoidHom.mem_ker.mp (quiet i h g.property))

end QIso.AxisProduct

