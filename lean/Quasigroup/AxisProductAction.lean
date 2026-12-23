import Quasigroup.AxisProductSplit
import Quasigroup.DetectorImage
import Quasigroup.DetectorPull

/-! Evaluate the action on the whole cover product. The retained matrix image acts on the same space as the left subgroup of the actual preimage. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

variable (E : Subgroup (∀ i, Covering π a i))
set_option synthInstance.maxHeartbeats 150000

open Mixed
variable {J : Type t}
local notation "Aut" => (AddMonoid.End V)ˣ

def units (V : Type u) [AddCommGroup V] : DistribMulAction (AddMonoid.End V)ˣ V where
  smul g x := g.val x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero g := map_zero g.val
  smul_add g := map_add g.val

def act : DistribMulAction (∀ i, Covering π a i) V :=
  letI := units V
  DistribMulAction.compHom V (motion d central)

theorem evaluate (g : ∀ i, Covering π a i) (x : V) :
    letI := units V
    letI := act d central
    motion d central g • x = g • x := rfl

theorem read (g : left d central E) (x : V) :
    letI := units V
    g • x = view d central E g • x := rfl

theorem finite_motion (V : Type u) [AddCommGroup V] [Finite V] : Finite (AddMonoid.End V)ˣ := by
  letI : Finite (AddMonoid.End V) := Finite.of_injective (fun f : AddMonoid.End V => (f : V → V))
    DFunLike.coe_injective
  exact Finite.of_injective Units.val Units.val_injective

theorem moves (i : ι) (x : component π a i) (y : V) :
    letI := act d central
    Pi.mulSingle i (down π a i x) • y = x.val • y := by
  have e : motion d central (Pi.mulSingle i (down π a i x)) = additiveRep G V x.val :=
    congrArg Prod.snd (single d central i x)
  exact DFunLike.congr_fun (congrArg Units.val e) y

end QIso.AxisProduct

