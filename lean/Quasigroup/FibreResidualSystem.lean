import Quasigroup.FibreResidualSolver
import Quasigroup.FibreWindowPart
import Quasigroup.FibreLinearSolve

/-! A single homogeneous system computes the annihilator of the detector. Its row vector is shared by every root and the correction columns are private to the root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    (L : Rows (ZMod p) E strip) (d : ℕ)

abbrev Unknown (L : Rows (ZMod p) E strip) (d : ℕ) :=
  Space L.D × (Index I d → Space E)

def constraint (i : Index I d) (l : Labels (L := L)) :
    Equation (ZMod p) (Unknown L d) where
  form := l.comp (LinearMap.fst _ _ _) -
    (L.boundary.dualMap l).comp ((LinearMap.proj i).comp (LinearMap.snd _ _ _))
  rhs := 0

def forms (i : Index I d) : List (Labels (L := L)) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  exact (search L.boundary d i.val).toList

theorem forms_iff (i : Index I d) (l : Labels (L := L)) :
    l ∈ forms L d i ↔ l ∈ listed L.boundary d i.val := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  rw [forms,mem_toList,search_iff]

def system : List (Equation (ZMod p) (Unknown L d)) :=
  (univ : Finset (Index I d)).toList.flatMap fun i => (forms L d i).map (constraint L d i)

theorem system_iff (x : Unknown L d) :
    (∀ r ∈ system L d, r.Holds x) ↔
      ∀ i : Index I d, ∀ l ∈ listed L.boundary d i.val, l x.1 = L.boundary.dualMap l (x.2 i) := by
  constructor
  · intro h i l hl
    apply sub_eq_zero.mp
    exact h _ (List.mem_flatMap.mpr ⟨i,mem_toList.mpr (mem_univ _),
      List.mem_map.mpr ⟨l,(forms_iff L d i l).mpr hl,rfl⟩⟩)
  intro h r hr
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp hr
  obtain ⟨l,a,rfl⟩ := List.mem_map.mp m
  exact sub_eq_zero.mpr (h i l ((forms_iff L d i l).mp a))

theorem projected (x : Space L.D) : x ∈ Clear L d ↔
    ∃ z : Index I d → Space E, ∀ r ∈ system L d, r.Holds (x,z) := by
  letI : ∀ j, Finite (L.D j) := fun j => Finite.of_surjective _ (L.legal j).mkQ_surjective
  letI : Module.Finite (ZMod p) (Space L.D) := Module.Finite.of_finite
  rw [Clear,clean,all_roots]
  constructor
  · intro h
    choose z hz using fun i : Index I d => h i.val i.property
    exact ⟨z,(system_iff L d _).mpr hz⟩
  rintro ⟨z,h⟩ R hR
  exact ⟨_,(system_iff L d _).mp h ⟨R,hR⟩⟩

end QIso.FibreResidual

