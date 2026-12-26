import Supplement.Recognition.Closure

/-!
# The group action determines perpendicularity

An equivariant bijection cannot exchange the two orbits of distinct
pairs. A third point on a totally singular line would violate the
common-neighbour test in the target.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {G : Type u} [Group G]

theorem Matches.symm {X : Type v} {Y : Type w} {ρ : G →* Equiv.Perm X}
    {σ : G →* Equiv.Perm Y} {f : X ≃ Y} (m : Matches ρ σ f) : Matches σ ρ f.symm := by
  intro g y
  apply f.injective
  rw [f.apply_symm_apply,m,f.apply_symm_apply]

theorem Doubly.map {X : Type v} {Y : Type w} {ρ : G →* Equiv.Perm X}
    {σ : G →* Equiv.Perm Y} {f : X ≃ Y} (d : Doubly ρ) (m : Matches ρ σ f) : Doubly σ := by
  intro x y z w a b
  obtain ⟨g,t,u⟩ := d _ _ _ _ (f.symm.injective.ne a) (f.symm.injective.ne b)
  refine ⟨g,?_,?_⟩
  · rw [←f.apply_symm_apply x,←m,t,f.apply_symm_apply]
  rw [←f.apply_symm_apply y,←m,u,f.apply_symm_apply]

variable {L W : Type w} [Field L] [AddCommGroup W] [Module L W]
  {O : Model K V} {D : Model L W}

def Collineation (f : PolarPoint O ≃ PolarPoint D) :=
  ∀ X Y, Orth X Y ↔ Orth (f X) (f Y)

theorem Collineation.symm {f : PolarPoint O ≃ PolarPoint D} (h : Collineation f) :
    Collineation f.symm := by
  intro X Y
  rw [h,f.apply_symm_apply,f.apply_symm_apply]

variable {C : Cover (Derived O) G} {E : Cover (Derived D) G} {f : PolarPoint O ≃ PolarPoint D}
  [Finite K] [Finite V] (hi : 35 < finrank K V)
  [Finite L] [Finite W] (hj : 35 < finrank L W)

include hi hj in
theorem orth_forward (m : Matches (polarAction C) (polarAction E) f)
    (X Y : PolarPoint O) (s : Orth X Y) : Orth (f X) (f Y) := by
  by_contra b
  have a := fun h : X = Y => nonorth_ne b (congrArg f h)
  have back (Z T : PolarPoint O) (t : ¬ Orth (f Z) (f T)) : Orth Z T := by
    obtain ⟨g,k,l⟩ := polar_pairs hj E (nonorth_ne b) (nonorth_ne t) (iff_of_false b t)
    rw [←m] at k l
    have e := (polar_invariant C g X Y).mpr s
    rwa [f.injective k,f.injective l] at e
  obtain ⟨Z,z,w,r⟩ := third a s
  obtain ⟨S,k,l,t,u⟩ := opposite_test hj (f.injective.ne z) (f.injective.ne w)
  obtain ⟨S,rfl⟩ := f.surjective S
  have o := join_closed r (back S X k) (back S Y l)
  have h : S ≠ Z := fun e => t (congrArg f e)
  obtain ⟨v,i,j⟩ := polar_pairs hi C h a (iff_of_true o s)
  have e := (polar_invariant E v (f S) (f Z)).mpr u
  rw [←m,←m,i,j] at e
  exact b e

include hi hj

theorem collinear (m : Matches (polarAction C) (polarAction E) f) : Collineation f := by
  intro X Y
  refine ⟨orth_forward hi hj m X Y,fun k => ?_⟩
  simpa only [f.symm_apply_apply] using orth_forward hj hi m.symm (f X) (f Y) k

theorem Collineation.between (h : Collineation f) (X Y Z : PolarPoint O) :
    Between X Y Z ↔ Between (f X) (f Y) (f Z) := by
  rw [between_iff hi,between_iff hj]
  constructor
  · intro b S
    obtain ⟨T,rfl⟩ := f.surjective S
    rw [←h,←h,←h]
    exact b T
  exact fun b S a c => (h S Z).mpr (b _ ((h S X).mp a) ((h S Y).mp c))

theorem ordinary_ne_polar (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] [Finite G]
    (B : Cover (Special K V) G) (E : Cover (Derived D) G) : False := by
  letI := ordinary_nonempty (by omega : 4 < finrank K V)
  letI := has_points hj D
  obtain ⟨e,m⟩ := (ordinary_least B p (by omega : 4 < finrank K V)).compare (polar_least hj E p) (polar_sharp hj E p)
  exact polar_not_doubly hj E ((ordinary_doubly p (by omega : 4 < finrank K V) B).map m)

end QIso.Supplement.Recognition
