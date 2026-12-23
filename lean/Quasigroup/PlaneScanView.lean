import Quasigroup.PlaneScanBuild

/-! The invariant at each stage refers to a possibly smaller reference space. Its implementation continues to use original vectors, so changing the reference space costs no copying or reindexing. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)
open Parabolic
variable {Y Z : Type v} [AddCommGroup Y] [AddCommGroup Z]
    {K : Type v} [Field K] [Module K Y] [Module K Z] {ρ : G →* AddAut Y}
    (M : Data.Model D Y K ρ) (c : K) (O : Polar.Model K Z)
    (j : Z →+ D.V) (L : List D.V) {n : ℕ}

structure View : Prop where
  nz : c ≠ 0
  full : ∀ w, w ∈ L ↔ ∃ x, j x = w
  acts : ∀ a : K, ∀ x, D.mul (M.code a) (j x) = j (a • x)
  pair : ∀ x y, B (j x) (j y) = M.code (c * O.B x y)

def Enough := ∀ x, O.q x = 0 → U (j x) = 0
def Sound := ∀ x, U (j x) = 0 → O.q x = 0

theorem root (nz : c ≠ 0) (O : Polar.Model K Y)
    (t : ∀ x y, B x y = M.code (c * O.B (M.e x) (M.e y))) :
    View D B M c O M.e.symm.toAddMonoidHom D.table.entries := by
  refine ⟨nz,fun w => ⟨fun _ => M.e.symm.surjective w,fun _ => D.table.all _⟩,?_,?_⟩
  · intro a x
    apply M.e.injective
    change M.e (D.mul _ (M.e.symm x)) = M.e (M.e.symm _)
    rw [M.acts,M.e.apply_symm_apply,M.e.apply_symm_apply]
  · intro x y
    change B (M.e.symm x) (M.e.symm y) = _
    rw [t,M.e.apply_symm_apply,M.e.apply_symm_apply]

namespace View
variable {D B M c O j L} (h : View D B M c O j L)
include h

theorem perp (x y : Z) : B (j x) (j y) = 0 ↔ O.B x y = 0 := by
  rw [h.pair,map_eq_zero_iff M.code M.injective,mul_eq_zero_iff_left h.nz]

theorem contains (x : Z) : j x ∈ L := (h.full _).mpr ⟨x,rfl⟩

end View

end QIso.PlaneScan

