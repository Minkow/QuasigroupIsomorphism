import Quasigroup.FibreLiftAxes

/-! Recover a translated kernel by showing the fibre condition on tuples. Projecting to the base removes exactly the independent coordinate shifts. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLift
open Short Glue Schreier
universe u v w t r
variable {H : Type u} [Group H] {G : Type v} [Group G] {π : H →* G} {P : Set H}
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 15200
open Active BatchSlice Finset
variable {I : Type w} [Fintype I] {K : I → Type t} [∀ i, Group (K i)]
    {J : Type r} {strip : J → Finset I}
    {D : Extension K π} {B : Extension.Tests π J} {A : System K strip}

variable (D : Extension K π) (T : ∀ i, List (K i)) (U : ∀ i, Subgroup (K i))
    (whole : ∀ i z, z ∈ T i ↔ z ∈ U i)
    (a : H) (fiber : ∀ x, a*D.shift x ∈ P ↔ ∀ i, x i ∈ U i)

include whole fiber in
theorem kernel_iff (g : H) :
    g ∈ groupOf (singles D T) ↔ a*g ∈ P ∧ π g = 1 := by
  rw [product D T whole]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨(fiber x).mpr (fun i => (Subgroup.mem_pi _).mp h i trivial),D.projected x⟩
  rintro ⟨p,e⟩
  obtain ⟨x,rfl⟩ := (D.fiber g).mp e
  exact ⟨x,(Subgroup.mem_pi _).mpr (fun i _ => (fiber x).mp p i),rfl⟩

structure Section (π : H →* G) where
  lift : (y : G) → y ∈ π.range → H
  right : ∀ y p, π (lift y p) = y

def sectionOf (π : H →* G) : Section π :=
  ⟨fun _ h => Exists.choose h,fun _ h => Exists.choose_spec h⟩

def seed (s : Section π) (y : G) (p : y ∈ π '' P) :=
  s.lift y (by obtain ⟨x,_,e⟩ := p; exact ⟨x,e⟩)

theorem seed_ok (s : Section π) (y : G) (p : y ∈ π '' P) :
    π (seed s y p) = y := s.right y _

end QIso.FibreLift

