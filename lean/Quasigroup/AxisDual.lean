import Quasigroup.ContraDual
import Quasigroup.AxisProjection

/-! The reverse orientation on covectors, together with the
fixed-space decomposition for two disjoint coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

variable {a b : Shape} {s t : G}

attribute [local instance] contra
variable {p : ℕ}

def coordinate (B : I → Type w) [∀ i, AddCommGroup (B i)] (i : I) :
    AddMonoid.End (Blocks B) := corner i i (AddMonoidHom.id (B i))

theorem coord_apply (i : I) (x : Blocks B) :
    coordinate B i x = Pi.single i (x i) := rfl

namespace Axis
variable (S : Axis K B i a s) (T : Axis K B j b t)
include S

theorem dual (f : Covector p (Blocks B)) :
    project a s (Covector p (Blocks B)) f = 0 := by
  apply DFunLike.ext
  intro x
  rw [contra_project,S.natural_inv,map_zero]
  rfl

theorem dual_inv (f : Covector p (Blocks B)) :
    project a s⁻¹ (Covector p (Blocks B)) f = f.comp (coordinate B i) := by
  apply DFunLike.ext
  intro x
  rw [contra_project,inv_inv,S.natural]
  rfl

theorem off_value (x : Blocks B) :
    s • x - Pi.single i ((s • x) i) = x - Pi.single i (x i) := by
  have e := S.split x
  rw [smul_sub,S.on_single] at e
  rw [S.at_block]
  exact e

theorem dual_split (f : Covector p (Blocks B)) :
    s • (f - f.comp (coordinate B i)) = f - f.comp (coordinate B i) := by
  apply DFunLike.ext
  intro x
  rw [contra_apply]
  change f (s⁻¹ • x) - f (Pi.single i ((s⁻¹ • x) i)) = f x - f (Pi.single i (x i))
  rw [←map_sub,←map_sub,←S.off_value (s⁻¹ • x),smul_inv_smul]

include T in
theorem dual_disjoint (h : i ≠ j) (p : ℕ) :
    DisjointOn s t⁻¹ (Covector p (Blocks B)) := by
  intro f
  refine ⟨_,_,S.dual_split f,?_,(sub_add_cancel _ _).symm⟩
  apply DFunLike.ext
  intro x
  rw [contra_apply,inv_inv,AddMonoidHom.comp_apply,coord_apply,T.outside _ _ h]
  rfl

end Axis
end QIso.BlockTest
