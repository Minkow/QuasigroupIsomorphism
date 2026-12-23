import Quasigroup.FinestPrimitive

/-! The block images on the kernel of the permutation action detect equality in the original representation. This also controls a constituent with a nontrivial kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction Clifford
namespace Layout
variable (D : Layout p G V) (irr : ¬ Reducible (⊤ : Subgroup G) p V)
  (best : D.Finest)

variable [Finite G]

theorem detects (g h : G) (x : V)
    (a : ∀ i : D.I, g ∈ D.stabilizer i) (c : ∀ i : D.I, h ∈ D.stabilizer i)
    (e : ∀ i, D.representation i ⟨g,a i⟩ = D.representation i ⟨h,c i⟩) :
    g • x = h • x := by
  apply D.coord.injective
  funext i
  letI := localAction D.coord D.maps i
  have k : (SmallSlot.action (D.stabilizer i) D.U) ⟨g,a i⟩ =
      (SmallSlot.action (D.stabilizer i) D.U) ⟨h,c i⟩ := congrArg Subtype.val (e i)
  have v := DFunLike.congr_fun k (D.coord x i)
  change (⟨g,a i⟩ : D.stabilizer i) • D.coord x i =
    (⟨h,c i⟩ : D.stabilizer i) • D.coord x i at v
  exact (local_eq D.coord D.maps i ⟨g,a i⟩ x).symm.trans
    (v.trans (local_eq D.coord D.maps i ⟨h,c i⟩ x))

def family (irr : ¬ Reducible (⊤ : Subgroup G) p V) (best : D.Finest)
    (f : ∀ g h : G, (∀ x : V, g • x = h • x) → g = h) : Family.{u,u,u} G D.I p where
  act := D.perm
  Q := D.row
  stab := D.stabilizer
  inside := D.kernel_le
  action := D.representation
  onto := D.full
  separate := fun x y e => Subtype.ext (f x y
    (fun v => D.detects _ _ v (fun i => D.kernel_le i x.property)
      (fun i => D.kernel_le i y.property) e))
  pos := D.positive
  irr := D.irreducible irr
  prim := D.primitive irr best

end Layout

end QIso.Finest

