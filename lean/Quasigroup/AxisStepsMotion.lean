import Quasigroup.AxisStepsPair

/-! Generators factor in the group. Products of these triples retain the required identity of actions even if the factors no longer multiply to the original element. -/
set_option autoImplicit false
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup Mixed
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {H K : Subgroup G} {p N : ℕ}
set_option maxHeartbeats 980000

namespace Pair
variable (r : Pair H K) (S : List G) (A : Actions H K V p N)
def both : (↥H × ↥K) →* AddMonoid.End V where
  toFun g := Cross.act (additiveRep H V) g.1 * Cross.act (additiveRep K V) g.2
  map_one' := by
    simp only [Prod.fst_one,Prod.snd_one,map_one,mul_one]
  map_mul' := by
    intro g h
    apply AddMonoidHom.ext
    intro x
    change (g.1*h.1) • (g.2*h.2) • x = g.1 • g.2 • h.1 • h.2 • x
    rw [mul_smul,mul_smul,A.commute h.1 g.2]

include A in
theorem aligned (g : r.joint S) (x : V) :
    r.source S g • x = r.first S g • r.second S g • x := by
  let a : (↥(groupOf S) × ↥H × ↥K) →* AddMonoid.End V :=
    (Cross.act (additiveRep (groupOf S) V)).comp (MonoidHom.fst _ _)
  let b := (both A).comp (MonoidHom.snd (groupOf S) _)
  have le : r.joint S ≤ a.eqLocus b := by
    apply (Subgroup.closure_le _).mpr
    intro y m
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (show y ∈ r.pack S from m)
    apply AddMonoidHom.ext
    intro t
    change z.val • t = (r.atG z.val).1.val • (r.atG z.val).2.val • t
    exact (congrArg (fun h : G => h • t) (r.law z.val)).trans (mul_smul ..)
  exact DFunLike.congr_fun (show a g.val = b g.val from le g.property) x

def motion (V : Type v) [AddCommGroup V] [DistribMulAction G V] :=
  DistribMulAction.compHom V (r.source S)

def maps : letI := r.motion S V; Maps (r.joint S) H K V :=
  letI := r.motion S V
  ⟨r.first S,r.second S,r.aligned S A⟩

def lifted (P : Patch (groupOf S) V) : letI := r.motion S V; Patch (r.joint S) V :=
  letI := r.motion S V
  Patch.fromFunction (P.error ∘ r.source S) (fun x y => by
    rw [Function.comp_apply,map_mul,P.cocycle]; rfl)

end Pair

end QIso.AxisSteps

