import Quasigroup.MixedSelect

/-! Commuting actions, with no independence of projections. The only
affine calls left at the bottom are on sections with a pure matrix action. -/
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

def suite (C : Type w) [Group C] (p N n : ℕ) : Smaller.{u,v,w} C p N n := by
  intro X _ _ _ less D _ _ _ _ h solve
  exact adaptive h solve (suite C p N (width X))
termination_by n
decreasing_by assumption

variable [Finite M] [Finite D] [IsSolvable D]

def mixed (h : Actions C D M p N) (solve : MatrixSolver.{u,v,w} C M) :
    Program.{u,v,w,r} C D M N :=
  adaptive h solve (suite C p N (width M))

variable [Finite G] [DistribMulAction G M] (h : Actions C D M p N)
    (solve : MatrixSolver.{u,v,w} C M) (x : Input G) (f : Maps G C D M)

theorem complete (P : Patch G M) (w : M) :
    let y := mixed h solve G x f P w
    y.calls ≤ (width M)^11 * (1+((width M+1)*(width M+1))^10*N) ∧
      ∀ g, P.error g = w ↔ y.reply.val.denotes g :=
  ⟨(mixed h solve G x f P w).within,(mixed h solve G x f P w).reply.property⟩

open Gluing.Calls

def solver {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) :
    Solver G M := by
  intro S P w
  let s : Input (groupOf S) := ⟨internal S,internal_all S,
    fun g L => member g.val (L.map (groupOf S).subtype),Sims.member_subtype ok _⟩
  let y := mixed h solve _ s (f.restrict (groupOf S)) P w
  exact listReply y.reply.val y.reply.property

end QIso.Mixed
