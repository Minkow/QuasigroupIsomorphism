import Quasigroup.MixedOrbit

/-! The induction parameter drops strictly on both sides of a cut
and on each block. The ambient matrix solver descends by section composition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type v} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

variable [Finite M] [Finite D] [IsSolvable D]
    (h : Actions C D M p N) (solve : MatrixSolver.{u,v,w} C M)

abbrev Smaller (C : Type w) [Group C] (p N n : ℕ) :=
  ∀ (X : Type v) [AddCommGroup X] [Finite X] [DistribMulAction C X],
    width X < n → ∀ (S : Type v) [Group S] [Finite S] [IsSolvable S] [DistribMulAction S X],
      Actions C S X p N → MatrixSolver.{u,v,w} C X → Program.{u,v,w,v} C S X N

variable (ih : Smaller.{u,v,w} C p N (width M)) {U : AddSubgroup M}

def both (z : Soluble.Linear.Invariant (additiveRep D M) U) :
    Program.{u,v,w,v} C D M N := by
  let l := h.invariant z.preserved
  let r : InvariantUnder D U := z.stable
  have t := smaller z.positive z.proper
  letI := onQuot l
  letI := onQuot r
  letI := Section.subAction l
  letI := Section.subAction r
  exact cut l r
    (ih _ t.2 D (h.quot l r) (solve.down (Section.quotient l (Section.neutral C M))))
    (ih _ t.1 D (h.part l r) (solve.down (Section.subspace l)))

def permuted (z : OrbitSum (additiveRep D M) U) : Program.{u,v,w,v} C D M N := by
  refine orbit h z ?_
  intro i
  let l := block_left h z i
  let r := block_right i
  letI := Section.subAction l
  letI := Section.subAction r
  have t : width (Family.slot i) < width M :=
    lt_of_eq_of_lt (congrArg (Nat.log 2) (block_order i)) (smaller z.positive z.proper).1
  exact ih _ t (stabilizes i) ((h.subgroup _).part l r) (solve.down (Section.subspace l))

end QIso.Mixed
