import Quasigroup.FibreTrailStep

/-! Factor each coordinate projection through its local row readings and the common known coordinates. Set the latter readings to zero to obtain a linear recovery map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreTrail
open Finset Module Gluing Glue Glue.Family
universe u v w
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {h a : ℕ}
    {k : Type v} [Field k] {E : V.Names → Type w} [∀ i, AddCommGroup (E i)]
    [∀ i, Module k (E i)] {L : V.Equations a k E}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 16500

theorem factor {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module k X] [Module k Y] [Module k Z] (f : X →ₗ[k] Y) (g : X →ₗ[k] Z)
    (h : ∀ x, f x = 0 → g x = 0) : ∃ b : Y →ₗ[k] Z, ∀ x, b (f x) = g x := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict f.range_rangeRestrict
  obtain ⟨b,hb⟩ := LinearMap.exists_extend (g.comp s)
  refine ⟨b,fun x => ?_⟩
  have right : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  have val : b (f x) = g (s (f.rangeRestrict x)) :=
    LinearMap.congr_fun hb (f.rangeRestrict x)
  rw [val]
  exact sub_eq_zero.mp (by rw [← map_sub]; exact h _ (by rw [map_sub,right,sub_self]))

theorem recover {U : Finset V.Names} {R : Finset (V.Strip a)} {i : V.Names} (h : Forces L U R i) :
    ∃ b : Space L.D →ₗ[k] E i, (∀ x, (∀ j ∈ R, x j = 0) → b x = 0) ∧
      ∀ y, (∀ t ∈ U, y t = 0) → b (L.boundary y) = y i := by
  let f := ((read k L.D R).comp L.boundary).prod (read k E U)
  let g : Space E →ₗ[k] E i := LinearMap.proj i
  have sub : ∀ x, f x = 0 → g x = 0 := by
    intro x e
    exact h x (fun t ht => congrFun (congrArg Prod.snd e) ⟨t,ht⟩)
      (fun j hj => congrFun (congrArg Prod.fst e) ⟨j,hj⟩)
  obtain ⟨b,hb⟩ := factor f g sub
  refine ⟨b.comp ((LinearMap.inl k _ _).comp (read k L.D R)),?_,?_⟩
  · intro x e
    have z : read k L.D R x = 0 := funext fun j => e _ j.property
    rw [LinearMap.comp_apply,LinearMap.comp_apply,z,map_zero,map_zero]
  intro y e
  change b (read k L.D R (L.boundary y),0) = g y
  rw [← hb]
  change _ = b (read k L.D R (L.boundary y),read k E U y)
  rw [show read k E U y = 0 from funext fun t => e _ t.property]

end QIso.FibreTrail

