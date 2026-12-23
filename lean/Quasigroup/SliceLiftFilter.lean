import Quasigroup.SliceLiftMenu
import Quasigroup.SliceLiftQuiet
import Quasigroup.SolublePolicy

/-! Apply the same finite menu to any prime-field section. A non-soluble image after the test requires a genuine surviving row of the coefficient characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

variable {D large d} (U : Menu D large d p)
open Tensor Mixed
variable {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    (tor : ∀ y : V, p • y = 0)
    (pass : ∀ t ∈ U.tests, wordAct V t [0,1,2] = 0)

include tor pass
omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker] in
theorem filtered (i : ι) (ne : p ≠ pn i) : Quiet π z (additiveRep G V) i :=
  let j : Rest pn p := ⟨i,ne⟩
  (U.rest j).forces tor (additiveRep G V) (pass _ ⟨Sum.inr j,rfl⟩)

theorem active_iff : ¬IsSolvable (Image G V) ↔
    ∃ i : Match pn p, ¬Quiet π z (additiveRep G V) i.val := by
  rw [Image,soluble_iff d]
  constructor
  · intro h
    push Not at h
    obtain ⟨i,ne⟩ := h
    exact ⟨⟨i,Eq.symm (by_contra (fun e => ne (filtered U tor pass i e)))⟩,ne⟩
  rintro ⟨i,e⟩ h
  exact e (h i.val)

end QIso.SliceLift

