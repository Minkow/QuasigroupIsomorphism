import Quasigroup.FibreLiftData

/-! The list of lift differences maps to exactly the given generator list as a set. This uses left translation by the inverse of the recovered representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
variable (d : Data π P) {b : G} {T : List G} (e : π '' P = coset b (groupOf T))

theorem projected (y : {x // x ∈ T}) :
    π ((rep d e)⁻¹ * d.recover (b*y.val) (translated e _ y.property)) = y.val := by
  rw [map_mul,map_inv,rep,(d.correct _ _).2,(d.correct _ _).2,inv_mul_cancel_left]

theorem visible : π '' {x | x ∈ keys d e} = {y | y ∈ T} := by
  ext y
  constructor
  · rintro ⟨x,p,rfl⟩
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp p
    rw [projected]
    exact a.property
  intro p
  exact ⟨_,List.mem_map.mpr ⟨⟨y,p⟩,List.mem_attach _ _,rfl⟩,projected d e ⟨y,p⟩⟩

theorem acting {W : Subgroup H} (eq : P = coset (rep d e) W) :
    {x | x ∈ keys d e} ⊆ W := by
  intro x p
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp p
  have h := (d.correct _ (translated e _ a.property)).1
  exact (Set.ext_iff.mp eq _).mp h

theorem onto {W : Subgroup H} (eq : P = coset (rep d e) W) :
    Subgroup.closure (π '' {x | x ∈ keys d e}) = W.map π := by
  rw [visible]
  ext z
  change z ∈ groupOf T ↔ _
  have m : b*z ∈ π '' P ↔ z ∈ groupOf T := by
    rw [e]
    change b⁻¹*(b*z) ∈ groupOf T ↔ _
    rw [inv_mul_cancel_left]
  rw [←m,eq]
  have r : π (rep d e) = b := (d.correct _ _).2
  constructor
  · rintro ⟨x,h,t⟩
    obtain ⟨u,p,rfl⟩ := mem_coset.mp h
    rw [map_mul,r] at t
    exact ⟨u,p,mul_left_cancel t⟩
  rintro ⟨u,p,rfl⟩
  exact ⟨_,mem_coset.mpr ⟨u,p,rfl⟩,by rw [map_mul,r]⟩

end QIso.FibreLift

