import Supplement.ComponentCount
import Supplement.AbelianWidth

/-!
# Lifting the component subgroups

The lifted components generate the full preimage. Distinct lifts commute
in the linear group by perfectness, not just in the projective group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}

def piece (f : P →* F) (i : Component S) := (i.val.map S.subtype).comap f

theorem piece_le (f : P →* F) (i : Component S) : piece f i ≤ S.comap f :=
  comap_mono (map_subtype_le i.val)

theorem generate (a : Atom S) (onto : Function.Surjective f) (i : Component S) (D : Subgroup P)
    (h : ∀ j : Component S, piece f j ≤ D) : S.comap f ≤ D := by
  have top : (D.map f).comap S.subtype = ⊤ := by
    apply Component.all_top a i
    intro j
    rw [←map_le_iff_le_comap]
    have l := map_mono (f := f) (h j)
    rwa [piece,map_comap_eq_self_of_surjective onto] at l
  have l : S ≤ D.map f := by
    intro x hx
    exact (show (⟨x,hx⟩ : S) ∈ (D.map f).comap S.subtype by rw [top]; trivial)
  have k : f.ker ≤ D := (ker_le_comap f (i.val.map S.subtype)).trans (h i)
  have m := comap_mono (f := f) l
  rwa [comap_map_eq,sup_eq_left.mpr k] at m

namespace Projection
variable (B : Projection A f)
include B

theorem piece_commutes [Nontrivial V] (a : Atom S) (na : Nonabelian S)
    (sub : S.comap f ≤ A.H) {i j : Component S} (ne : i ≠ j) :
    ∀ x ∈ piece f i, ∀ y ∈ piece f j, x*y = y*x := by
  intro x hx
  apply B.lift_commute ((piece_le f j).trans sub)
    (sub (piece_le f i hx)) (Component.image_perfect a na j)
  intro y hy
  obtain ⟨u,hu,t⟩ := mem_map.mp (show f x ∈ i.val.map S.subtype from hx)
  obtain ⟨w,hw,rfl⟩ := mem_map.mp hy
  rw [←t,←map_mul,←map_mul,Component.commute ne hu hw]

theorem piece_width [Finite V] [Finite K] (a : Atom S) (na : Nonabelian S)
    (i j : Component S) : A.width (piece f i) ≤ A.width (piece f j) := by
  obtain ⟨g,rfl⟩ := Component.conjugate a na i j
  obtain ⟨w,rfl⟩ := B.onto g
  apply A.conj_le w
  intro x hx
  obtain ⟨u,hu,t⟩ := mem_map.mp (show f x ∈ i.val.map S.subtype from hx)
  apply mem_comap.mpr
  rw [map_mul,map_mul,map_inv,←t]
  exact ⟨Component.turn a (f w) u,mem_map_of_mem _ hu,rfl⟩

theorem piece_two [Finite V] [Nontrivial V] (sub : S.comap f ≤ A.H)
    (i : Component S) : 2 ≤ A.width (piece f i) :=
  A.at_least_two ((piece_le f i).trans sub)
    (B.nonscalar (mt (map_eq_bot_iff_of_injective i.val S.subtype_injective).mp
      i.property.nonzero))

theorem piece_order [Finite V] (sub : S.comap f ≤ A.H) (i : Component S) :
    Nat.card i.val ≤ Nat.card K ^ A.width (piece f i) := by
  have e := Nat.card_congr (i.val.equivMapOfInjective S.subtype S.subtype_injective).toEquiv
  rw [e]
  exact (Nat.card_le_card_of_surjective _ (B.surj _)).trans (A.group_order
    ((piece_le f i).trans sub))

end Projection
end QIso.Supplement.Matrix.Frame
