import Quasigroup.FibreWindowLift
import Quasigroup.CrossReturn
import Quasigroup.StateImage

/-! Read the homogeneous subgroup off the generator list of a single successful comparison. The representative is lifted by the stored image section. No search through the base group is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing Equiv Short Schreier Finset
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws Module
variable [DecidableEq I] [DecidableEq J] (d : ℕ) (w : Space L.D)

structure Stage where
  first : H
  ok : U.err first - w ∈ Clear L d
  keys : List G
  generates : groupOf keys = U.answer S d

variable [FiniteDimensional (ZMod p) (Space L.D)] (P : Lift π)
    (r : π.range) (T : List π.range)
    (h : (reply (some (r,T))).Correct (grid U S d 0 w).covers)

theorem accepts (g : H) : (grid U S d 0 w).covers (π.rangeRestrict g) ↔
    U.err g - w ∈ Clear L d := by
  rw [coverage,U.detected,map_zero,add_zero]

include h in
theorem anchor : U.err (P.up r) - w ∈ Clear L d := by
  rw [←accepts U S,P.right,h]
  exact mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩

include P h in
theorem homogeneous (g : H) :
    π.rangeRestrict g ∈ groupOf T ↔ π g ∈ U.answer S d := by
  have e := h (π.rangeRestrict (P.up r * g))
  rw [accepts,U.preimage S d _ w (anchor U S d w P r T h)] at e
  change π g ∈ U.answer S d ↔ r⁻¹ * π.rangeRestrict (P.up r * g) ∈ groupOf T at e
  rw [map_mul,P.right,inv_mul_cancel_left] at e
  exact e.symm

def stage (h : (reply (some (r,T))).Correct (grid U S d 0 w).covers) : Stage U S d w where
  first := P.up r
  ok := anchor U S d w P r T h
  keys := T.map π.range.subtype
  generates := by
    rw [Sims.project]
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨g,rfl⟩ := π.rangeRestrict_surjective y
      exact (homogeneous U S d w P r T h g).mp m
    rintro ⟨g,m,rfl⟩
    exact ⟨_,(homogeneous U S d w P r T h g).mpr ⟨g,m,rfl⟩,rfl⟩

end QIso.FibreWindow

