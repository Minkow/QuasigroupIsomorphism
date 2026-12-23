import Quasigroup.MatrixCostChildren

/-! Charge the split selected on the actual soluble image, with the same samples and target. Only the prime branch is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type r} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

open Soluble.Linear Family
variable [Finite M] [Finite D] [IsSolvable D] (h : Actions C D M p N)
    {s : MatrixSolver.{u,v,w} C M} (fee : Charge s b)

open Cross Soluble.Search
variable {f : Smaller.{u,v,w} C p N (width M)} (rec : Subcalls f b)
    [Fact p.Prime]

def decision [Nontrivial M] [DecidableEq M] [Finite G] (V : Samples M (width M+1))
    (x : Input G) (q : Maps G C D M) (room : Nat.card G < 2^(n+1))
    (P : Patch G M) (w : M) :
    Bill (chooseStep h s f V x q room P w).calls b := by
  let E := q.right.range
  letI := imageAct E M
  haveI : Finite (Image E M) := Finite.of_surjective _ (additiveRep E M).rangeRestrict_surjective
  haveI : IsSolvable (Image E M) := solvable_of_surjective
    (additiveRep E M).rangeRestrict_surjective
  let a := (h.subgroup E).image
  let i := image_injective E M
  let src := V.source _ i x q.actual.image.right q.onto room
  let size : Cross.Small M p (width M+1) := ⟨h.killed,width_small M⟩
  let u := search i size a.cycle src
  exact dispatch a fee rec (Mixed.choice u.answer) G x q.actual.image P w

def next : Invoice (adaptive h s f) b := by
  rw [Mixed.when_prime]
  unfold primeStep
  by_cases t : Subsingleton M
  · rw [dif_pos t]
    exact fun _ _ _ _ _ _ _ _ => Bill.empty _ _
  rw [dif_neg t]
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp t
  let V := Samples.ofSmall (⟨h.killed,width_small M⟩ : Cross.Small M p (width M+1))
  intro J _ _ _ x q P w
  exact decision h fee rec V x q (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card J)) P w

end QIso.MatrixCost

