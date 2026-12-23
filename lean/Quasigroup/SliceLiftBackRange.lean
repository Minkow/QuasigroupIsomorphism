import Quasigroup.SliceLiftGraph
import Quasigroup.SliceLiftQuiet

/-! On returning to the original group the tested perfect slice is exactly its corresponding stable derived subgroup. In particular silence is intrinsic to the original projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
    (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))
variable {i : ι} {n : ℕ} (ontoZ : ∀ i, Function.Surjective (z i))

omit [Finite G] [Fintype ι] [∀ i, Finite (W i)] in
theorem axis_returns (i : ι) (s : Function.Surjective (z i)) :
    (Separation.axis (up π z) i).map (back π z) = Separation.axis π i := by
  apply le_antisymm
  · rintro _ ⟨x,m,rfl⟩ j ne
    rw [coord,show up π z x j = 1 from m j ne,map_one]
  intro g m
  obtain ⟨x,e⟩ := s (π g i)
  have h : (g,Pi.mulSingle i x) ∈ square π z := by
    intro j
    change π g j = z j (Pi.mulSingle i x j)
    by_cases a : i = j
    · subst j; rw [Pi.mulSingle_eq_same,e]
    rw [Pi.mulSingle_eq_of_ne (Ne.symm a),map_one]
    exact m j a
  exact ⟨⟨_,h⟩,fun j a => Pi.mulSingle_eq_of_ne (Ne.symm a) _,rfl⟩

include sur perf ontoZ in
theorem exact_return (pf : Perfect (component π n i)) :
    Cover.image π z (stage π z) i = component π n i := by
  refine le_antisymm (returns sur perf i n) ?_
  unfold Cover.image above component
  rw [Separation.projection,axis_returns i (ontoZ i)]
  apply pf.contained
  have pc : ∀ i, Perfect (⊤ : Subgroup (C i)) := fun i => by
    have k := (perf i).image (z i)
    rwa [Subgroup.map_top_of_surjective _ (ontoZ i)] at k
  intro g m
  exact (components sur pc n).off i g m

variable {Y : Type*} [Group Y] (ρ : G →* Y)
include sur perf ontoZ in
theorem intrinsic (pf : Perfect (component π n i)) :
    Quiet π z ρ i ↔ component π n i ≤ ρ.ker := by
  rw [quiet_iff,exact_return sur perf ontoZ pf]

end QIso.SliceLift

