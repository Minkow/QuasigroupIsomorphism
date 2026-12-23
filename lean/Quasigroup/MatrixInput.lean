import Quasigroup.MixedInput

/-! Reuse the same sifting table to generate the projection kernel and
to test membership in every subgroup of the actual matrix image. -/
set_option autoImplicit false
namespace QIso.Mixed
open Short Sims
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
    {x : Input G} {π : G →* C}

structure Projection (x : Input G) (π : G →* C) where
  table : Lifter G C
  ok : Exact table π x.gens

namespace Projection
variable (s : Projection x π)

theorem all : (groupOf x.gens).map π = π.range := by
  rw [x.all,←MonoidHom.range_eq_map]

theorem lift (c : π.range) : π (s.table.back c.val) = c.val :=
  (s.ok.lift _ (by rw [all]; exact c.property)).2

def test (c : π.range) (R : List π.range) :=
  x.member (s.table.back c.val) (s.table.lifts (R.map π.range.subtype))

theorem test_iff (c : π.range) (R : List π.range) : s.test c R = true ↔ c ∈ groupOf R := by
  have le : groupOf (R.map π.range.subtype) ≤ (groupOf x.gens).map π := by
    rw [all,project]
    exact fun _ ⟨z,_,e⟩ => e ▸ z.property
  rw [test,x.test,s.ok.lifts_eq le,x.all,top_inf_eq,Subgroup.mem_comap,s.lift,project,
    Subgroup.mem_map]
  exact ⟨fun ⟨y,h,e⟩ => Subtype.ext e ▸ h,fun h => ⟨c,h,rfl⟩⟩

def projected : Input π.range :=
  ⟨x.gens.map π.rangeRestrict,by
    rw [project,x.all,Subgroup.map_top_of_surjective _ π.rangeRestrict_surjective],
    s.test,s.test_iff⟩

theorem kernel : groupOf s.table.kernel = π.rangeRestrict.ker := by
  rw [s.ok.kernel,x.all,top_inf_eq,MonoidHom.ker_rangeRestrict]

def typed (K : Subgroup G) (V : List G) (h : groupOf V = K) : List K :=
  V.attach.map fun z => ⟨z.val,h ▸ (show z.val ∈ groupOf V from Subgroup.subset_closure z.property)⟩

theorem typed_all (K : Subgroup G) (V : List G) (h : groupOf V = K) :
    groupOf (typed K V h) = ⊤ := by
  subst K
  exact internal_all V

def fiber : Input π.rangeRestrict.ker :=
  x.sub _ _ (typed_all _ _ s.kernel)

theorem length : s.fiber.gens.length = s.table.kernel.length := by
  simp only [fiber,Input.sub,typed,List.length_map,List.length_attach]

theorem test_length (R : List π.range) :
    (s.table.lifts (R.map π.range.subtype)).length = s.table.kernel.length + R.length := by
  simp only [Lifter.lifts,List.length_append,List.length_map]

end Projection

end QIso.Mixed
