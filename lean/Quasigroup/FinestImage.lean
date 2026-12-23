import Quasigroup.FinestPowers

/-! The joint image on all constituent modules has a faithful tuple of irreducible actions of the original total dimension. Its kernel is a p-group in every faithful representation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing
variable (S : Series p G V)

namespace Series

def joint := Cut.pack (fun i => (S.A i).view)
abbrev W := S.joint.range
def changeGroup : G →* S.W := S.joint.rangeRestrict

theorem full : Function.Surjective S.changeGroup :=
  S.joint.rangeRestrict_surjective

instance finite [Finite G] : Finite S.W :=
  Finite.of_surjective _ S.full

def view (i : S.I) : S.W →* AddAut (S.A i).V :=
  (Pi.evalMonoidHom (fun j => AddAut (S.A j).V) i).comp S.joint.range.subtype

theorem factor (i : S.I) (g : G) : S.view i (S.changeGroup g) = (S.A i).view g := rfl

def piece (i : S.I) : Constituent S.W p where
  V := (S.A i).V
  act := DistribMulAction.compHom _ (S.view i)
  irr := by
    rintro ⟨U,t,a,b⟩
    exact (S.A i).irr ⟨U,fun g => t ⟨S.changeGroup g.val,mem_top _⟩,a,b⟩

theorem joint_faith : Faithful S.piece := by
  intro g h a
  apply Subtype.ext
  funext i
  exact AddEquiv.ext (a i)

theorem fixed {g : G} (m : g ∈ S.changeGroup.ker) (i : S.I) (y : (S.A i).V) :
    g • y = y :=
  DFunLike.congr_fun (show (S.A i).view g = 1 from
    congrFun (congrArg Subtype.val (MonoidHom.mem_ker.mp m)) i) y

theorem prime_kernel (f : Function.Injective (SmallSlot.action G V)) :
    IsPGroup p S.changeGroup.ker := by
  intro g
  let b := (Fintype.card S.I).log2 + 1
  have h : Fintype.card S.I ≤ p^b := (Nat.lt_log2_self (n := Fintype.card S.I)).le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)
  refine ⟨b,Subtype.ext (f ?_)⟩
  change SmallSlot.action G V (g.val ^ (p^b)) = SmallSlot.action G V 1
  rw [map_one]
  exact AddEquiv.ext (S.unipotent _ (S.fixed g.property) h)

theorem soluble [Finite G] (f : Function.Injective (SmallSlot.action G V)) :
    IsSolvable S.changeGroup.ker := by
  haveI := (S.prime_kernel f).isNilpotent
  infer_instance

variable [Finite G]

def blocks := system S.piece S.joint_faith

theorem total : ∑ i, (S.blocks.Q i).a = finrank (ZMod p) V :=
  (volume S.piece S.joint_faith).trans S.dimension

end Series

end QIso.Finest

