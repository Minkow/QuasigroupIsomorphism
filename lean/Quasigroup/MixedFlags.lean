import Quasigroup.MixedTheorem
import Quasigroup.CoordinateFlag

/-! A bounded flag of the matrix module supplies every terminal
call, also for the trivial matrix action by scalar coordinates. -/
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

variable {U V : AddSubgroup M} [DistribMulAction G M] {n : ℕ}

theorem pull_flag (s : Stages C b U V n) (π : G →* C)
    (eq : ∀ (g : G) (x : M), g • x = π g • x) :
    Stages G b U V n := by
  induction s with
  | same => exact .same
  | extend h le lim _ ih =>
    refine .extend ?_ le lim ih
    intro g x m
    rw [eq]
    exact h _ _ m

def byFlag (s : Stages C b (⊥ : AddSubgroup M) ⊤ n) : MatrixSolver.{u,v,w} C M := by
  intro Y _ _ _ R J _ _ _ x π eq P w
  let L := P.program w (pull_flag (R.flag s) π eq)
  exact L.compute x.member x.test x.gens x.all

def trivialMatrix (fix : ∀ (c : C) (x : M), c • x = x) (p : ℕ)
    [Fact p.Prime] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M] :
    MatrixSolver.{u,v,w} C M :=
  byFlag (CoordinateFlag.trivial C fix p)

variable [Finite M] [Finite D] [IsSolvable D]

def flagged (h : Actions C D M p N) (s : Stages C b (⊥ : AddSubgroup M) ⊤ n) :
    Program.{u,v,w,r} C D M N :=
  mixed h (byFlag s)

end QIso.Mixed
