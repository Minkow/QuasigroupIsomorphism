import Quasigroup.BlockRoots
import Quasigroup.CrossedFilter

/-! A single forward block rotation and the two opposite
orientations needed by a shear. -/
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

structure Axis (K : Type d) [Field K] (B : I → Type w) [∀ i, AddCommGroup (B i)]
    [∀ i, Module K (B i)] {G : Type u} [Group G] [DistribMulAction G (Blocks B)]
    (i : I) (a : Shape) (s : G) where
  A : End K (B i)
  ann : a.forward A = 0
  at_block : ∀ x : Blocks B, (s • x) i = A (x i)
  outside : ∀ (x : Blocks B) j, j ≠ i → (s • x) j = x j

namespace Axis
variable (S : Axis K B i a s) (T : Axis K B j b t)
include S

theorem on_single (x : B i) :
    s • (Pi.single i x : Blocks B) = Pi.single i (S.A x) := by
  funext r
  by_cases e : r = i
  · subst r
    rw [S.at_block,Pi.single_eq_same,Pi.single_eq_same]
  rw [S.outside _ _ e,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e]

theorem fixed {x : Blocks B} (h : x i = 0) : s • x = x := by
  funext r
  by_cases e : r = i
  · subst r
    rw [S.at_block,h,map_zero]
  exact S.outside x _ e

theorem off (h : i ≠ j) (x : B j) : s • (Pi.single j x : Blocks B) = Pi.single j x :=
  S.fixed (Pi.single_eq_of_ne h x)

theorem inverse_off (h : i ≠ j) (x : B j) :
    s⁻¹ • (Pi.single j x : Blocks B) = Pi.single j x :=
  inv_smul_eq_iff.mpr (S.off h x).symm

theorem split (x : Blocks B) :
    s • (x-Pi.single i (x i)) = x-Pi.single i (x i) :=
  S.fixed (by rw [Pi.sub_apply,Pi.single_eq_same,sub_self])

theorem commutes (R : Roots K B G) (h : i ≠ j) (T : Axis K B j b t) :
    Commute s t := by
  apply R.ext
  intro x
  rw [mul_smul,mul_smul]
  funext l
  by_cases e : l = i
  · subst l
    rw [S.at_block,T.outside _ _ h,T.outside _ _ h,S.at_block]
  by_cases f : l = j
  · subst l
    rw [S.outside _ _ e,T.at_block,T.at_block,S.outside _ _ e]
  rw [S.outside _ _ e,T.outside _ _ f,T.outside _ _ f,S.outside _ _ e]

include T in
theorem disjoint (h : i ≠ j) : DisjointOn s t⁻¹ (Blocks B) :=
  fun x => ⟨_,_,S.split x,T.inverse_off h.symm (x i),(sub_add_cancel _ _).symm⟩

end Axis
end QIso.BlockTest
