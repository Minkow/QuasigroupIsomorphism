import Quasigroup.MixedProblem

/-! At most one enumeration on any path. On its kernel the source
action is the prescribed matrix action, even for coupled projections. -/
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

variable [DistribMulAction G M] (f : Maps G C D M)

theorem left_only (g : f.right.ker) (x : M) :
    g • x = f.left.comp f.right.ker.subtype g • x := by
  change g.val • x = f.left g.val • x
  rw [f.law,MonoidHom.mem_ker.mp g.property,one_smul]

variable [Finite D]

def enumerate (bound : Nat.card D ≤ b) (s : Input G) :
    Patch.Restriction f.right.ker s.gens b := by
  apply Patch.buildRestriction _ (fun g => decide (f.right g = 1)) _ _
    (fun _ => decide_eq_true_iff) s.all
  exact by_values f.right bound fun _ _ _ _ e => MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,e,inv_mul_cancel])

variable [Finite M] [Nontrivial M]

def last (bound : Nat.card D ≤ maxImage N (width M)) (solve : MatrixSolver.{u,v,w} C M) :
    Program.{u,v,w,r} C D M N := by
  intro J _ _ _ x q P w
  let d := enumerate q bound x
  let y := x.sub q.right.ker d.generators d.generates
  let k := solve M (Section.same C M) _ y (q.left.comp q.right.ker.subtype)
    (left_only q) (P.on q.right.ker)
  let s := d.combineCalls P w fun t => (P.on q.right.ker).single t (le_refl 1) (k t)
  exact s.widen (by rw [mul_one]; exact terminal_cost (width_pos _))

end QIso.Mixed
