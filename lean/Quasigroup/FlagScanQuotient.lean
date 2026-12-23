import Quasigroup.BlockScanFinest
import Quasigroup.SmallMoveInitial

/-! A computable action on an invariant quotient. Reduction to representatives agrees with the action used in the intrinsic series proof. Equality uses just one subspace membership test. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

def testEq (D : Submodule (ZMod p) V) [DecidablePred (· ∈ D)] : DecidableEq (V ⧸ D) :=
  fun x y => Quotient.recOnSubsingleton₂ (s₁ := D.quotientRel) (s₂ := D.quotientRel)
    (motive := fun a b => Decidable (a = b)) x y (fun a b =>
      decidable_of_iff (a-b ∈ D) (Submodule.Quotient.eq D).symm)

def linear (g : G) := D.mapQ D
  ((SmallSlot.action G V g).toAddMonoidHom.toZModLinearMap p) (fun _ m => h g _ m)

theorem linear_mk (g : G) (x : V) :
    linear h g (D.mkQ x) = D.mkQ (g • x) := rfl

def action : DistribMulAction G (V ⧸ D) where
  smul g x := linear h g x
  one_smul x := by
    obtain ⟨y,rfl⟩ := D.mkQ_surjective x
    exact congrArg D.mkQ (one_smul G y)
  mul_smul g k x := by
    obtain ⟨y,rfl⟩ := D.mkQ_surjective x
    exact congrArg D.mkQ (mul_smul g k y)
  smul_zero g := map_zero (linear h g)
  smul_add g := map_add (linear h g)

theorem action_eq : action h = Finest.quot h := by
  apply DistribMulAction.ext
  funext g x
  obtain ⟨y,rfl⟩ := D.mkQ_surjective x
  exact (linear_mk h g y).trans (Finest.quot_move h g y).symm

end QIso.FlagScan

