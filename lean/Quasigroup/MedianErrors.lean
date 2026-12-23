import Quasigroup.MedianSelect
import Quasigroup.MedianDefects

/-! Two explicit defect lists. One consists of values over zero. The other consists of residue characters annihilating the projected domain. -/
set_option autoImplicit false
namespace QIso.Median
open Finset
universe u v w t s i j
open Sampler Interpolate
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y]
  {U : AddSubgroup (X × Y)} {P : Finset (X × Y)} {xs : List X}

def values (P : Finset (X × Y)) := (P.filter fun z => z.1 = 0).image Prod.snd

def tests (xs : List X) (P : Finset (X × Y)) :=
  (maps (Fintype.card X) xs).filter fun f => ∀ z ∈ P, f z.1 = 0

omit [Fintype X] in
theorem value_iff (rep : Names P U) : Names (values P) (vertical U) := by
  intro y
  rw [values,mem_image,mem_vertical]
  constructor
  · rintro ⟨⟨u,v⟩,h,rfl⟩
    obtain ⟨e,q⟩ := mem_filter.mp h
    change u = 0 at q
    subst u
    exact (rep _).mp e
  intro h
  exact ⟨(0,y),mem_filter.mpr ⟨(rep _).mpr h,rfl⟩,rfl⟩

theorem is_map (full : ∀ x, x ∈ xs) {f : X → ZMod (Fintype.card X)}
    (h : f ∈ maps (Fintype.card X) xs) :
    ∃ g : X →+ ZMod (Fintype.card X), ⇑g = f := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  obtain ⟨T,e,rfl⟩ := mem_image.mp h
  obtain ⟨g,rfl⟩ := (listed _ _).mp e
  exact ⟨g,funext fun x => table_extends _ _ _ (Fourier.Greedy.read_in x
    ⟨g x,Sampler.recorded g (full x)⟩)⟩

omit [DecidableEq Y] in
theorem test_iff (full : ∀ x, x ∈ xs) (rep : Names P U)
    (f : X → ZMod (Fintype.card X)) :
    f ∈ tests xs P ↔ ∃ g : X →+ ZMod (Fintype.card X), ⇑g = f ∧ domain U ≤ g.ker := by
  letI := AddCommGroup.zmodModule (annihilates (X := X))
  rw [tests,mem_filter]
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨g,rfl⟩ := is_map full h
    refine ⟨g,rfl,fun x m => ?_⟩
    obtain ⟨y,t⟩ := (mem_domain U _).mp m
    exact e _ ((rep (x,y)).mpr t)
  rintro ⟨g,rfl,e⟩
  exact ⟨all_maps full g,fun z h => e ((mem_domain U _).mpr ⟨z.2,(rep _).mp h⟩)⟩

end QIso.Median

