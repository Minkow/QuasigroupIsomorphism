import Quasigroup.StateImage
import Quasigroup.CoordinateProgram
import Quasigroup.TrivialKernel

/-! Any successful correction call supplies the common zero
kernel. No second call for target zero is necessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Short Glue Schreier
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] {π : G →* B} (P : Patch G M)

def onGoal (N : Subgroup G) (z : M) : Goal G where
  source := P.homogeneous ⊓ N
  accepts g := g ∈ N ∧ P.error g = z
  cosets u hu g := by
    rw [Subgroup.mem_inf,and_comm,P.full_coset hu.2]
    refine and_congr_right fun _ => ⟨fun m => N.mul_mem (N.inv_mem hu.1) m,fun t => ?_⟩
    simpa only [mul_inv_cancel_left] using N.mul_mem hu.1 t

def Correction (N : Subgroup G) (fix : M → State G) :=
  ∀ z, (reply (fix z)).Correct (P.onGoal N z).accepts

theorem obtained {N : Subgroup G} {fix : M → State G} (h : P.Correction N fix)
    {z : M} {n : G} {S : List G} (e : fix z = some (n,S)) :
    (n ∈ N ∧ P.error n = z) ∧ groupOf S = P.homogeneous ⊓ N := by
  have t := (Records.matches_iff (P.onGoal N z) (fix z)).mpr (h z)
  rw [e] at t
  exact t

namespace Quiet
variable (q : Quiet π M)
    {I : Type t} {R : Type r} [AddCommGroup R] [Finite R] [DecidableEq R]
    (e : M →+ (I → R)) (L : List I) (b : ℕ)
    (S : List π.ker) (member : G → List G → Bool)

def coordinate (w : M) : State G :=
  Sims.push π.ker.subtype (Equations.compute (fun x : π.ker => P.error x.val)
    e L b (fun g T => member g.val (T.map π.ker.subtype)) S w)

include q in
theorem coordinated (inj : Function.Injective e) (all : ∀ i, i ∈ L)
    (cap : Nat.card R ≤ b) (gen : groupOf S = ⊤)
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) :
    P.Correction π.ker (coordinate P e L b S member) := by
  intro z
  exact Sims.push_subtype _ (fun g => P.error g = z)
    (Equations.correct (fun x : π.ker => P.error x.val) e L b (Sims.member_subtype ok π.ker)
      (fun x y => q.add P x.property y.val) inj all cap gen z)

end Quiet
end QIso.Gluing.Patch
