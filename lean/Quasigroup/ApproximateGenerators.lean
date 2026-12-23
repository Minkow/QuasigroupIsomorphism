import Quasigroup.NormStep

/-! The approximate group at a new level is obtained from arbitrary
lifts of the preceding generators and a basis of the entire layer.
After solving, the basis used for the exact group is smaller. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} {B : Type v} [Ring R] [Ring B]

variable [StarRing R] [StarRing B]
open Layer

namespace Step
variable (D : Step R B)

def full : AddSubgroup R :=
  AddSubgroup.ofSub {y | D.π y = 0} ⟨0,map_zero _⟩ (by
    rintro x (hx : D.π x = 0) y (hy : D.π y = 0)
    simp only [Set.mem_setOf_eq,map_add,map_neg,hx,hy,neg_zero,zero_add])

variable {p : ℕ} [Module (ZMod p) R] (Y : Set R)
    (basis : Submodule.span (ZMod p) Y = D.full.toZModSubmodule p)

include basis

theorem lifts_layer : Subgroup.closure (D.layer.principal Y) = D.project.ker := by
  have mem : ∀ y ∈ Y, y ∈ D.layer.J := by
    intro y hy
    rw [D.in_layer]
    show y ∈ D.full.toZModSubmodule p
    rw [← basis]
    exact Submodule.subset_span hy
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨y,_,hy,rfl⟩
    exact MonoidHom.mem_ker.mpr ((D.kernel _).mpr (D.layer.bump_reduce y hy))
  have le : Submodule.span (ZMod p) Y ≤
      (D.layer.licensed (Subgroup.closure (D.layer.principal Y))).toZModSubmodule p := by
    apply Submodule.span_le.mpr
    exact fun y hy => ⟨mem y hy,Subgroup.subset_closure ⟨y,hy,_,rfl⟩⟩
  rw [basis] at le
  intro g hg
  obtain ⟨y,hy,rfl⟩ := (D.layer.pure _).mp ((D.kernel _).mp (MonoidHom.mem_ker.mp hg))
  have h : y ∈ D.full := (D.in_layer _).mp hy
  exact (show y ∈ D.layer.licensed _ from le h).choose_spec

theorem lift_generators (S : Set Bˣ) (gen : Subgroup.closure S = exactGroup B)
    (f : ↥S → Rˣ) (projects : ∀ s, D.project (f s) = s.val) :
    Subgroup.closure (Set.range f ∪ D.layer.principal Y) = D.layer.approx := by
  apply Gluing.generate_lifts D.project
  · rintro _ ⟨s,rfl⟩
    change f s ∈ D.layer.approx
    rw [D.approx,projects,← gen]
    exact Subgroup.subset_closure s.property
  · have h : D.project '' Set.range f = S := by
      apply Set.Subset.antisymm
      · rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
        rw [projects]
        exact s.property
      exact fun x hx => ⟨_,Set.mem_range_self ⟨x,hx⟩,projects ⟨x,hx⟩⟩
    rw [h,gen,D.image]
  rw [D.lifts_layer Y basis,eq_comm,inf_eq_right]
  intro x hx
  rw [D.approx,MonoidHom.mem_ker.mp hx]
  exact Subgroup.one_mem _

end Step
end QIso.Congruence
