import Quasigroup.CrossAction

/-! Use the additive span of the kernel operators. The kernel of
conjugation there is exactly the preimage of their centralizer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable (ρ : Rep G M) (R : Subgroup G)

def fixed : AddSubgroup M where
  carrier := {v | ∀ x ∈ R, act ρ x v = v}
  zero_mem' _ _ := map_zero _
  add_mem' {v w} a b x m := by rw [map_add,a x m,b x m]
  neg_mem' {v} a x m := by rw [map_neg,a x m]

def hull : AddSubgroup (End M) := AddSubgroup.closure (act ρ '' (R : Set G))

variable [R.Normal]

theorem fixed_stable : Stable ρ (fixed ρ R) := by
  intro x v m y n
  have e : x⁻¹*y*x ∈ R := by simpa using (inferInstance : R.Normal).conj_mem y n x⁻¹
  have a : act ρ (x⁻¹*y*x) v = v := m _ e
  calc
    _ = act ρ (y*x) v := (act_mul ..).symm
    _ = act ρ (x*(x⁻¹*y*x)) v := by rw [←mul_assoc,mul_inv_cancel_left]
    _ = _ := by rw [act_mul,a]

theorem hull_stable : Stable (adj ρ) (hull ρ R) := by
  intro x
  suffices hull ρ R ≤ (hull ρ R).comap (act (adj ρ) x) from fun _ m => this m
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨y,m,rfl⟩
  change act (adj ρ) x (act ρ y) ∈ hull ρ R
  rw [on_element]
  exact AddSubgroup.subset_closure
    ⟨_,(inferInstance : R.Normal).conj_mem y m x,rfl⟩

def onFix : Rep G (fixed ρ R) := part (fixed_stable ρ R)

def onHull : Rep G (hull ρ R) := part (hull_stable ρ R)

theorem fixed_kernel : R ≤ (onFix ρ R).ker := by
  intro x m
  apply (part_ker (fixed_stable ρ R)).mpr
  exact fun _ h => h x m

theorem next : Next R ρ.ker (onHull ρ R).ker := by
  intro H
  rw [commutator_le]
  constructor
  · intro a x m y n
    exact (on_element_iff ρ x y).mp
      ((part_ker (hull_stable ρ R)).mp (a m) _ (AddSubgroup.subset_closure ⟨y,n,rfl⟩))
  intro f x m
  apply (part_ker (hull_stable ρ R)).mpr
  have le : hull ρ R ≤ (act (adj ρ) x).eqLocus (1 : End (End M)) := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨y,h,rfl⟩
    exact (on_element_iff ρ x y).mpr (f x m y h)
  exact fun _ h => le h

theorem detects (t : (onFix (adj ρ) R).ker = ⊤) : Detects R ρ.ker := by
  intro H q
  apply commutator_le.mpr
  intro x _ y m
  have z : act ρ y ∈ fixed (adj ρ) R := by
    intro r n
    rw [commutator_comm] at q
    exact (on_element_iff ρ r y).mpr (q (commutator_mem_commutator n m))
  have e : x ∈ (onFix (adj ρ) R).ker := by rw [t]; trivial
  exact (on_element_iff ρ x y).mp ((part_ker (fixed_stable (adj ρ) R)).mp e _ z)

theorem two_tests [Group.IsNilpotent R] (p : Perfect (⊤ : Subgroup G))
    (a : (onFix (adj ρ) R).ker = ⊤)
    (b : (onFix (adj (onHull ρ R)) R).ker = ⊤) : ρ.ker = ⊤ :=
  collapse p (detects ρ R a) (detects (onHull ρ R) R b) (next ρ R)

end QIso.Cross
