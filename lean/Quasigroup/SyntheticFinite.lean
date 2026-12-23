import Quasigroup.SyntheticLineModel

/-! Pass to a finite indexing type without a universe assumption on the input labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

universe v
variable {Y : Type v} [DecidableEq Y] (N : Rank Y) (S : Finset Y)

def lab (i : Fin S.card) : Y := (S.equivFin.symm i).val

omit [DecidableEq Y] in
theorem belongs (i : Fin S.card) : lab S i ∈ S := (S.equivFin.symm i).property

omit [DecidableEq Y] in
theorem lab_inj : Function.Injective (lab S) :=
  fun _ _ e => S.equivFin.symm.injective (Subtype.ext e)

omit [DecidableEq Y] in
@[simp] theorem recover (x : Y) (h : x ∈ S) : lab S (S.equivFin ⟨x,h⟩) = x :=
  congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,h⟩)

theorem full : univ.image (lab S) = S := by
  ext x
  exact ⟨fun t => by obtain ⟨i,_,rfl⟩ := mem_image.mp t; exact belongs S i,
    fun h => mem_image.mpr ⟨_,mem_univ _,recover S x h⟩⟩

theorem laws (u : PointSpace N S) : PointSpace (N.pull (lab S)) univ := by
  constructor
  · intro a _
    rw [pull_has,image_empty]
    exact u.live _ (belongs S a)
  · intro a _ b _ t
    rw [pull_has,image_singleton] at t
    exact lab_inj S (u.simple _ (belongs S a) _ (belongs S b) t)
  · change 4 ≤ N.r (univ.image (lab S))
    rw [full]
    exact u.dimension
  · intro a _ b _ n
    obtain ⟨x,h,v⟩ := u.third _ (belongs S a) _ (belongs S b) ((lab_inj S).ne n)
    refine ⟨S.equivFin ⟨x,h⟩,mem_univ _,?_⟩
    constructor
    · simpa only [pull_has,image_insert,image_empty,recover] using v.on
    · simpa only [pull_has,image_insert,image_empty,recover] using v.first
    simpa only [pull_has,image_insert,image_empty,recover] using v.second
  intro a _ b _ c _ d _ n t m
  change N.r (({a,b,c,d} : Finset (Fin S.card)).image (lab S)) ≤ 3 at m
  rw [image_insert,image_insert,image_insert,image_singleton] at m
  obtain ⟨x,h,v,w⟩ := u.plane _ (belongs S a) _ (belongs S b) _ (belongs S c)
    _ (belongs S d) ((lab_inj S).ne n) ((lab_inj S).ne t) m
  refine ⟨S.equivFin ⟨x,h⟩,mem_univ _,?_⟩
  simpa only [pull_has,image_insert,image_singleton,recover] using And.intro v w

def relabel (M : LineModel (N.pull (lab S)) univ) : LineModel N S where
  K := M.K
  V := M.V
  f x := if h : x ∈ S then M.f (S.equivFin ⟨x,h⟩) else 0
  nz x h := by rw [dif_pos h]; exact M.nz _ (mem_univ _)
  covers v n := by
    obtain ⟨i,_,a,m⟩ := M.covers v n
    refine ⟨lab S i,belongs S i,a,?_⟩
    rw [dif_pos (belongs S i)]
    change a • M.f (S.equivFin (S.equivFin.symm i)) = v
    rw [S.equivFin.apply_symm_apply]
    exact m
  line x a y b z c := by
    rw [dif_pos a,dif_pos b,dif_pos c,← M.line _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)]
    rw [pull_has,image_insert,image_singleton,recover,recover,recover]

theorem coordinatize (u : PointSpace N S) : Nonempty (LineModel N S) := by
  let P : Space := {X := Fin S.card, R := N.pull (lab S), law := laws N S u}
  obtain ⟨M⟩ := Vec.exists_model P
  exact ⟨relabel N S M⟩

theorem veblenYoung : VeblenYoung.{v} :=
  by intro Y _ R T e; exact coordinatize R T e

end QIso.Geometry.Synthetic

