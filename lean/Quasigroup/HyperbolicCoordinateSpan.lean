import Quasigroup.HyperbolicCoordinateGroup

/-! All off-diagonal signed coordinate roots generate the intrinsic group. In addition to the linear copy it is enough to use one upper and one lower root. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
open Signed Detection Matrix
variable [DecidableEq I] {i j : I}

theorem axes_seeds (s : Shape K) (m : i ≠ j) : ∀ d, Seed s (onAxes s I) d := by
  intro d
  cases d
  · refine ⟨neg K i,(-s.η) • pos K i,neg K j,(-s.η) • pos K j,
      rfl,(show Faces true (pos K i) from rfl).scale _,rfl,
      (show Faces true (pos K j) from rfl).scale _,(standard s _).reorient,
      (standard s _).reorient,?_,?_⟩
    · rw [scale',show s.form (neg K j) (pos K i) = 0 from symm
        (by rw [neg_read]; exact Pi.single_eq_of_ne m.symm _),mul_zero]
    exact Carries.of_mem (axes_mixed s I) (axes_root s .neg .neg m 1)
  exact ⟨pos K i,neg K i,pos K j,neg K j,rfl,rfl,rfl,rfl,standard s _,standard s _,
    by rw [neg_read]; exact Pi.single_eq_of_ne m _,
    Carries.of_mem (axes_mixed s I) (axes_root s .pos .pos m 1)⟩

theorem axes_eq (s : Shape K) (r : 12 < Fintype.card I) :
    onAxes s I = elementaryGroup s I := by
  haveI := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card I by omega)
  obtain ⟨i,j,m⟩ := exists_pair_ne I
  exact le_antisymm (axes_basic _ _) (spanning (axes_mixed _ _) (axes_seeds s m) r)

theorem region_full (s : Shape K) (r : 12 < Fintype.card I) :
    (concrete s I).region true Set.univ = ⊤ := by
  apply Subgroup.map_injective (elementaryGroup s I).subtype_injective
  rw [←MonoidHom.range_eq_map,Subgroup.range_subtype]
  exact axes_eq s r

def frame (s : Shape K) (r : 12 < Fintype.card I) :
    Frame (I := I) s (elementaryGroup s I) :=
  (has_roots s I).frame (by omega) (region_full s r)

def elementaryCoordinates (s : Shape K) (r : 12 < Fintype.card I) :
    Ordinary.Coordinates K I (elementaryGroup s I) :=
  (has_roots s I).formCoordinates (by omega) (region_full s r)

end QIso.Hyperbolic

