import Quasigroup.AxisStepsTarget
import Quasigroup.VectorChainAccess

/-! Reduction to a matrix-only task on the perfect term. The soluble image case is retested on each irreducible section, since that section may lose all previously active rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

open Separation Cross
variable {K H : Subgroup G} [Fact p.Prime] (tor : ∀ v : V, p • v = 0) (simpV : Simple G V)

open SliceLift
variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {pn : ι → ℕ} {a : ℕ} [Finite G] [IsSolvable π.ker] [Finite V]
    (v : Chart π pn a b) (off : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1120000

open Mixed Soluble.Linear
variable [Fintype ι] {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {N : ℕ} (bound : Nat.card I ≤ N)
    {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 8192

variable (large : 256*(b+1)^3 < a)
set_option maxHeartbeats 1760000
def Core (p : ℕ) [Fact p.Prime] :=
  letI := Adic.perm σ (ZMod p)
  ∀ {M : Type u} [AddCommGroup M] [DistribMulAction G M] [Finite M],
    Section G (I → ZMod p) M → Simple G M → (∀ y : M, p • y = 0) →
    (∀ s : Fin 3 → Match pn p, wordAct M (v.family large s) [0,1,2] = 0) →
    (∀ i, p ≠ pn i → component π a i ≤ (additiveRep G M).ker) →
    (∃ i : Match pn p, ¬component π a i.val ≤ (additiveRep G M).ker) →
    ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G M).ker →
    ImageSolver (finalPart G a) M

include v in
omit [Finite V] in
theorem nontrivial (n : ¬IsSolvable (Image G V)) :
    ∃ i, ¬component π a i ≤ (additiveRep G V).ker := by
  by_contra! h
  apply n
  apply (soluble_iff v.atlas (additiveRep G V)).mpr
  intro i
  exact (intrinsic v.full v.central_perfect v.onto_roof _ (v.axis_perfect i)).mpr (h i)

def pieces (h : Core v σ large p)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
    (pass : ∀ s : Fin 3 → Match pn p, wordAct V (v.family large s) [0,1,2] = 0)
    (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker) :
    Pieces.{u} G V := by
  letI := Adic.perm σ (ZMod p)
  intro M _ _ _ T irr
  let Q := R.trans T
  have killed := prime_killed σ Q
  by_cases sol : IsSolvable (Image G M)
  · exact affine killed ((permutation σ (ZMod p) bound).section_of Q) sol (Sims.decides deg base)
  have q := fun i ne => (quiet i ne).trans (on_section T)
  have act : ∃ i : Match pn p, ¬component π a i.val ≤ (additiveRep G M).ker := by
    obtain ⟨i,n⟩ := nontrivial v sol
    exact ⟨⟨i,Eq.symm (by_contra fun e => n (q i e))⟩,n⟩
  exact combine killed irr v q σ bound base deg Q
    (fromImage (VectorChain.cutBase base (finalPart G a)) killed
      (h Q irr killed (fun i => T.word_zero (pass i)) q act (local_to_global killed irr v q)))

def active (h : Core v σ large p) : v.Active large σ p := by
  intro M _ _ _ R _ pass q _
  exact assemble (Sims.decides deg base) (pieces v σ bound base deg large h R pass q)

end QIso.AxisSteps

