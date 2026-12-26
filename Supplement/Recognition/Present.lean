import Supplement.Recognition.Families
import Supplement.ScalarCenter

/-!
# From a row to its point action

The kernel of the central quotient acts by scalars, as proved using
the fixed lines of a one-vector stabilizer.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
open Sesqui Subgroup
variable {J : Subgroup (V ≃ₗ[K] V)} {f : Family}

theorem present [Finite K] [Nontrivial V] (r : Row K V J f) :
    (J = ⊤ ∧ f = .linear) ∨ ∃ O : Model K V, J = fullGroup O ∧ f = family O := by
  cases r with
  | linear => exact Or.inl ⟨rfl,rfl⟩
  | unitary B n i h =>
    let O := plainForm B (unitary_adjust B n i h)
    have k := unitary_width (O := O) rfl n h
    refine Or.inr ⟨O,(Forms.plain_group O rfl).symm,?_⟩
    rw [family,if_neg k.1,if_neg k.2]
  | symplectic B _ a _ =>
    let O := plainForm B (fun x => ⟨0,by simp [a x]⟩)
    have k := alternating_width (O := O) rfl a
    refine Or.inr ⟨O,(Forms.plain_group O rfl).symm,?_⟩
    rw [family,k,if_neg (Finite.one_lt_card (α := K)).ne',if_pos rfl]
  | odd B q t o _ =>
    let O := Symmetry.refined B q t.homogeneous t.polar
    refine Or.inr ⟨O,(Forms.marked_group O rfl).2.symm,?_⟩
    rw [family,if_pos (marked_width (O := O) rfl),if_neg o]
  | plus B q t e s =>
    let O := Symmetry.refined B q t.homogeneous t.polar
    refine Or.inr ⟨O,(Forms.marked_group O rfl).2.symm,?_⟩
    rw [family,if_pos (marked_width (O := O) rfl),if_pos e,if_pos ((marked_half (O := O) rfl).mpr s)]
  | minus B q t e s =>
    let O := Symmetry.refined B q t.homogeneous t.polar
    refine Or.inr ⟨O,(Forms.marked_group O rfl).2.symm,?_⟩
    rw [family,if_pos (marked_width (O := O) rfl),if_pos e,
      if_neg (mt (marked_half (O := O) rfl).mp s)]

def centralCover {T : Subgroup (V ≃ₗ[K] V)} (s : Separates T)
    {G : Type u} [Group G] (e : (T ⧸ center T) ≃* G) : Cover T G where
  π := e.toMonoidHom.comp (QuotientGroup.mk' (center T))
  onto := e.surjective.comp QuotientGroup.mk_surjective
  scalar g h := by
    apply (s.center_iff_scalar g).mp
    apply (QuotientGroup.eq_one_iff _).mp
    exact e.injective (h.trans (map_one e).symm)

theorem separates [Finite K] [Finite V] (hi : 35 < finrank K V) (r : Row K V J f) :
    Separates (⁅J,J⁆ : Subgroup _) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  rcases present r with ⟨rfl,_⟩|⟨O,rfl,_⟩
  · exact linear_separated (by omega)
  exact Isometry.separated O hi

end QIso.Supplement.Recognition
