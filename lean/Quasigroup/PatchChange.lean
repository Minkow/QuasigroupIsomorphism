import Quasigroup.FrameChange

/-! Pull a chart on the target back along a relabelling. The
coefficient chosen on the second reference is forced by its mark. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.Change
open Geometry Geometry.Rank Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {B : Frame X} {C : Frame Y} {W : World B} {Z : World C}
    (u : Change W Z) (G : Patch C)

theorem preimage (x : X) : x ∈ G.area.image u.e.symm ↔ u.e x ∈ G.area := by
  constructor
  · intro h
    obtain ⟨y,m,rfl⟩ := mem_image.mp h
    rwa [Equiv.apply_symm_apply]
  intro h
  exact mem_image.mpr ⟨_,h,u.e.symm_apply_apply x⟩

theorem maps {S : Finset X} (sub : S ⊆ G.area.image u.e.symm) :
    S.image u.e ⊆ G.area := image_subset_iff.mpr fun x hx => (u.preimage G x).mp (sub hx)

def pull : Patch B where
  K := G.K
  V := G.V
  area := G.area.image u.e.symm
  frame := by
    intro x h
    apply (u.preimage G x).mpr
    apply G.frame
    rw [← u.fixed]
    exact mem_image_of_mem _ h
  closed := by
    intro S x sub e
    exact (u.preimage G x).mpr (G.closed (u.maps G sub) ((u.r.has S x).mp e))
  f x := G.f (u.e x)
  nz x h := G.nz _ ((u.preimage G x).mp h)
  covers w ne := by
    obtain ⟨d,h,k,eq⟩ := G.covers w ne
    exact ⟨u.e.symm d,mem_image_of_mem _ h,k,by rwa [Equiv.apply_symm_apply]⟩
  span S sub d hd := by
    rw [u.r.has,G.span _ (u.maps G sub) _ ((u.preimage G d).mp hd),coord,coe_image,
      Set.image_image]
    rfl

theorem ray (d : X) (x : G.V) : (u.pull G).Ray d x ↔ G.Ray (u.e d) x :=
  ⟨fun h => ⟨(u.preimage G d).mp h.mem,h.ne,h.along⟩,
    fun h => ⟨(u.preimage G d).mpr h.mem,h.ne,h.along⟩⟩

theorem first_vector : (u.pull G).f B.a = G.f C.a := congrArg G.f u.first

theorem second_vector : (u.pull G).second = G.second := by
  have a := (u.ray G _ _).mp (u.pull G).baseline.1
  have b := (u.ray G _ _).mp (u.pull G).baseline.2
  have g : G.Ray (u.e B.c) ((u.pull G).f B.a + (u.pull G).second) := b
  unfold e at a g
  rw [u.second] at a
  rw [u.mark,u.first_vector] at g
  exact G.origin.mark_unique C.ab a G.baseline.1 g G.baseline.2

theorem reference (d : X) : (u.pull G).reference d = G.reference (u.e d) := by
  by_cases is : d = B.a
  · subst d
    simp only [Patch.reference,if_true,e,u.first,u.second_vector]
  have ne : u.e d ≠ C.a := by rw [← u.first]; exact u.e.injective.ne is
  rw [Patch.reference,if_neg is,Patch.reference,if_neg ne,u.first_vector]

theorem placed (l : B.Label) (x : G.V) :
    (u.pull G).Placed l x ↔ G.Placed (u.label l) x := by
  rcases l with _ | ⟨d,m⟩
  · exact Iff.rfl
  rw [u.label_mark,Patch.Placed,Patch.Placed,u.ray,u.marker_apply]
  apply and_congr_right'
  change (u.pull G).Ray m.val ((show G.V from (u.pull G).reference d) + x) ↔ _
  rw [u.ray,u.reference]

theorem inside (l : B.Label) : B.In (u.pull G).area l ↔ C.In G.area (u.label l) := by
  rcases l with _ | ⟨d,m⟩
  · exact Iff.rfl
  exact u.preimage G d

theorem eval {l : B.Label} (h : B.In (u.pull G).area l) :
    (u.pull G).eval l = G.eval (u.label l) :=
  ((u.placed G _ _).mp ((u.pull G).eval_placed h)).eval_eq.symm

end QIso.Projective.Change
