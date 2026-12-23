import Quasigroup.MixedSamples
import Quasigroup.MixedStep

/-! Search on precisely the soluble image of the current source. The
left projection is unchanged, even when it determines the right one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

open Cross Soluble.Search
variable [Finite M] [Finite D] [IsSolvable D]
    (h : Actions C D M p N) (s : MatrixSolver.{u,v,w} C M)
    (rec : Smaller.{u,v,w} C p N (width M))

def choice {E : Type v} [Group E] [DistribMulAction E M] [Nontrivial M] :
    Answer (additiveRep E M) N (width M+1) → Split E M N
  | .cut U keep => .cut U keep
  | .blocks U sum => .blocks U sum
  | .small limit => .small limit

def chooseStep [Fact p.Prime] [Nontrivial M] [DecidableEq M] [Finite G] [DistribMulAction G M]
    (V : Samples M (width M+1)) (x : Input G) (f : Maps G C D M)
    (room : Nat.card G < 2^(b+1)) :
    ∀ (P : Patch G M) (w : M), P.Counted w (budget N (width M)) := by
  let E := f.right.range
  letI := imageAct E M
  haveI : Finite (Image E M) := Finite.of_surjective _ (additiveRep E M).rangeRestrict_surjective
  haveI : IsSolvable (Image E M) := solvable_of_surjective
    (additiveRep E M).rangeRestrict_surjective
  let a := (h.subgroup E).image
  let i := image_injective E M
  let src := V.source _ i x f.actual.image.right f.onto room
  let size : Cross.Small M p (width M+1) := ⟨h.killed,width_small M⟩
  let q := search i size a.cycle src
  exact dispatch a s rec (choice q.answer) G x f.actual.image

def primeStep [Fact p.Prime] : Program.{u,v,w,r} C D M N := by
  by_cases t : Subsingleton M
  · exact zero
  haveI : Nontrivial M := not_subsingleton_iff_nontrivial.mp t
  let V := Samples.ofSmall (⟨h.killed,width_small M⟩ : Cross.Small M p (width M+1))
  intro J _ _ _ x f
  exact chooseStep h s rec V x f (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Nat.card J))

def adaptive : Program.{u,v,w,r} C D M N :=
  if pr : p.Prime then
    letI : Fact p.Prime := ⟨pr⟩
    primeStep h s rec
  else step h s rec

theorem when_prime [Fact p.Prime] : adaptive h s rec = primeStep h s rec := by
  unfold adaptive
  rw [dif_pos (Fact.out (p := p.Prime))]

end QIso.Mixed
