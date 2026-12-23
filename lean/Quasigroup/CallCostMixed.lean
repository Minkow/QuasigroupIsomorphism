import Quasigroup.CallCostRecord
import Quasigroup.SolubleAffine

/-! Expose the mixed counter carried together with a verified matrix answer. In the soluble case the terminal subroutine acts on the trivial group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Mixed Gluing.Calls
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}


variable [Finite G] [Finite M] [DistribMulAction G M]

structure Audit (s : Solver G M) (b : ℕ) where
  read : Task G M b
  same : erase read = s

variable [Finite D] [IsSolvable D] (h : Actions C D M p N)
    (solve : MatrixSolver.{u,v,w} C M) (f : Maps G C D M)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

def recordMixed : Audit (Mixed.solver h solve f ok) (budget N (width M)) := by
  let run (S : List G) (P : Patch (groupOf S) M) (w : M) :=
    let s : Input (groupOf S) := ⟨internal S,internal_all S,
      fun g L => member g.val (L.map (groupOf S).subtype),Sims.member_subtype ok _⟩
    mixed h solve _ s (f.restrict (groupOf S)) P w
  refine ⟨fun S P w => ?_,?_⟩
  · let x := run S P w
    exact (listReply x.reply.val x.reply.property,⟨x.calls,Nat.lt_succ_of_le x.within⟩)
  rfl

def widen {s : Solver G M} (x : Audit s a) (le : a ≤ b) : Audit s b :=
  ⟨fun S P w => ((x.read S P w).1,⟨(x.read S P w).2.val,
    lt_of_lt_of_le (x.read S P w).2.isLt (Nat.succ_le_succ le)⟩),x.same⟩

def easy [pr : Fact p.Prime] (k : ∀ x : M, p • x = 0)
    (cy : Powers (additiveRep G M) N) (sol : IsSolvable (Image G M)) :
    Audit (Mixed.affine k cy sol ok) (budget N (width M)) := by
  letI modp : Module (ZMod p) M := AddCommGroup.zmodModule k
  letI dimp : FiniteDimensional (ZMod p) M := Module.Finite.of_finite
  have a : Actions (⊥ : Subgroup G) G M p N := by
    refine ⟨?_,k,cy⟩
    intro c d x
    rw [fixed_bot,fixed_bot]
  letI := imageAct G M
  letI : Finite (Image G M) := Finite.of_surjective _ (additiveRep G M).rangeRestrict_surjective
  exact recordMixed a.image (@trivialMatrix M _ ↥(⊥ : Subgroup G) _ _ fixed_bot p pr modp dimp)
    (no_left G M).image ok

end QIso.CallCost

