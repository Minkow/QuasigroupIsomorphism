import Quasigroup.UniformParameter
import Quasigroup.CornerQuotient

/-! Verify the generating property directly from the action of the
rectangular matrices and the two parameter identities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest.Uniform
open Corners Module
universe u v w d
variable {I : Type v} {B : Type w} [AddCommGroup B]
    {K : Type d} [Field K] [Module K B] {C : Type u} [Group C]
    [DistribMulAction C (Blocks (fun _ : I => B))] {i j k : I}
    {d : I → C} {A : End K B}

variable (R : Roots K (fun _ : I => B) C)

namespace Acts
variable (h : Acts d A)
include h

theorem single (i : I) (x : B) :
    d i • (Pi.single i x : Blocks (fun _ : I => B)) = Pi.single i (A x) := by
  funext k
  by_cases e : k = i
  · subst k
    rw [h.onBlock,Pi.single_eq_same,Pi.single_eq_same]
  rw [h.away _ _ _ e,Pi.single_eq_of_ne e,Pi.single_eq_of_ne e]

theorem fixed (e : i ≠ j) (x : B) :
    d j • (Pi.single i x : Blocks (fun _ : I => B)) = Pi.single i x := by
  funext k
  by_cases a : k = j
  · subst k
    rw [h.onBlock,Pi.single_eq_of_ne e.symm,map_zero]
  rw [h.away _ _ _ a]

include R

theorem commute (e : i ≠ j) : Commute (d i) (d j) := by
  apply R.ext
  intro v
  rw [mul_smul,mul_smul]
  funext k
  by_cases a : k = i
  · subst k
    rw [h.onBlock,h.away _ _ _ e,h.away _ _ _ e,h.onBlock]
  by_cases b : k = j
  · subst k
    rw [h.away _ _ _ a,h.onBlock,h.onBlock,h.away _ _ _ a]
  rw [h.away _ _ _ a,h.away _ _ _ b,h.away _ _ _ b,h.away _ _ _ a]

theorem parameters (e : i ≠ j) :
    RootParameters (post B A) (pre B A) (d i) (d j) (R.root i j e) where
  addition := R.root_add e
  comm := h.commute R e
  left X := by
    apply R.ext
    intro v
    rw [mul_smul,mul_smul,R.act,R.act,smul_add,h.single,h.away _ _ _ e.symm]
    rfl
  right X := by
    rw [eq_inv_mul_iff_mul_eq,←mul_assoc,mul_inv_eq_iff_eq_mul]
    apply R.ext
    intro v
    rw [mul_smul,mul_smul,R.act,R.act,smul_add,h.fixed e,h.onBlock]
    rfl
  law := h.law.law

theorem member (e : i ≠ j) (X : End K B) : R.root i j e X ∈ twoSites d i j :=
  (h.parameters R e).belongs X

theorem covers : Covers d := by
  intro U m
  exact R.gen U fun _ _ e X => m _ _ e (h.member R e X)

end Acts

end QIso.BlockTest.Uniform
