import Quasigroup.SliceLiftSingle

/-! A soluble action of the ambient group is characterized by the disappearance of its local perfect groups. The equivalence does not require a splitting of the given quotient. -/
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
variable {Y : Type*} [Group Y] (ρ : G →* Y)

def Quiet (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i) (ρ : G →* Y) (i : ι) : Prop :=
  (ρ.comp (send π z i)).ker = ⊤

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker] in
theorem quiet_iff (i : ι) :
    Quiet π z ρ i ↔ Cover.image π z (stage π z) i ≤ ρ.ker := by
  constructor
  · rintro h _ ⟨x,m,rfl⟩
    exact (show (⟨x,m⟩ : localGroup π z i) ∈ (ρ.comp (send π z i)).ker by rw [h]; trivial)
  intro h
  exact eq_top_iff.mpr fun x _ => h ⟨x.val,x.property,rfl⟩

omit [IsSolvable π.ker] in
theorem quiet_of_soluble (sol : IsSolvable ρ.range) (i : ι) : Quiet π z ρ i := by
  have h := (Subgroup.map_eq_bot_iff _).mp
    ((local_perfect π z i).image (ρ.rangeRestrict.comp (send π z i))).dies
  apply eq_top_iff.mpr
  intro x m
  exact MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp (h m)))

include d in
theorem soluble_iff : IsSolvable ρ.range ↔ ∀ i, Quiet π z ρ i := by
  refine ⟨quiet_of_soluble ρ,fun h => silent π ρ ?_⟩
  have c := slices π z d.full d.covers d.perfect (stage π z)
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨g,m,e⟩ := c.project Finset.univ w
  have le := Finset.sup_le (s := Finset.univ)
    (fun i _ => (quiet_iff ρ i).mp (h i))
  exact ⟨g,le m,funext (fun i => e i (Finset.mem_univ _))⟩

end QIso.SliceLift

