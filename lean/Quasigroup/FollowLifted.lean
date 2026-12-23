import Quasigroup.FollowNamed
import Quasigroup.OutlineEvaluate

/-! The two subtype inclusions identify the chosen local table with the next ambient subtable, and the root fibre with the previous one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Outline
variable {M b j m : ℕ}
  (H : Stage P) (I : Finset H.Orbits) {A : Finset (H.scope I).Orbits}
  {D' : OrbitData (P.restrict (H.saturated I)) (H.scope I).Orbits b M}
  {vy : VeblenYoung.{u}} (U : Layout D' A m k j vy)
  (ok : D'.Valid) (index : D'.index = (H.scope I).index) (zero : D'.root = (H.scope I).root)
  (J : Finset H.Orbits) (eq : U.names.image (H.includeScope I).name = J)

include index zero eq in
theorem lifted_all :
    Set.range (fun x : ↥U.extension => x.val.val) = (↑(H.spanned J) : Set α) := by
  have a := (H.includeScope I).spread U.names
  rw [named_span U index zero,eq] at a
  refine Eq.trans ?_ a
  exact Set.ext fun _ =>
    ⟨by rintro ⟨x,rfl⟩; exact ⟨x.val,x.property,rfl⟩,
      by rintro ⟨x,i,rfl⟩; exact ⟨⟨x,i⟩,rfl⟩⟩

include index zero in
theorem lifted_old :
    (fun x : ↥U.extension => x.val.val) '' ((U.base ok).S : Set ↥U.extension) = ↑H.S := by
  ext x
  constructor
  · rintro ⟨y,i,rfl⟩
    exact (H.scope_iff I _).mp ((named_root index zero _).mp ((U.in_base ok y).mp i))
  intro h
  let x₀ : ↥(H.spanned I) := ⟨x,H.contains I h⟩
  have v : x₀ ∈ D'.known := (named_root index zero _).mpr ((H.scope_iff I x₀).mpr h)
  exact ⟨⟨x₀,U.has_root v⟩,(U.in_base ok _).mpr v,rfl⟩

def lifted : Place (U.profile ok) H (expand H J) where
  i := ⟨fun x => x.val.val,fun _ _ u => Subtype.ext (Subtype.ext u)⟩
  prod _ _ := rfl
  all := lifted_all H I U index zero J eq
  root := lifted_old H I U ok index zero

end QIso.Follow

