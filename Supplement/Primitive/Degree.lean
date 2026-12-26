import Quasigroup.SimpleSize
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# Nonabelian simple groups cannot act faithfully on four letters

The Klein four group and the sign map give a soluble series. This
will apply to the base of a product action as well as to point
stabilizers in an almost simple group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}

theorem four_soluble : IsSolvable (Perm (Fin 4)) := by
  have c : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  let U := alternatingGroup.kleinFour (Fin 4)
  letI : IsKleinFour U := alternatingGroup.kleinFour_isKleinFour c
  letI : IsSolvable U := isSolvable_of_comm fun a b => by
    rw [←IsKleinFour.inv_eq_self (a*b),mul_inv_rev,IsKleinFour.inv_eq_self,IsKleinFour.inv_eq_self]
  let A := alternatingGroup (Fin 4)
  letI : IsSolvable A := by
    apply solvable_of_ker_le_range U.subtype (Abelianization.of (G := A))
    rw [range_subtype,Abelianization.ker_of]
    exact (alternatingGroup.kleinFour_eq_commutator c).ge
  apply solvable_of_ker_le_range A.subtype (Perm.sign (α := Fin 4))
  rw [range_subtype]
  exact le_refl _

theorem small_soluble (h : n ≤ 4) : IsSolvable (Perm (Fin n)) := by
  letI := four_soluble
  exact solvable_of_solvable_injective (Perm.viaEmbeddingHom_injective (Fin.castLEEmb h))

variable [IsSimpleGroup T]

theorem degree {Y : Type v} [Finite Y] (na : Nonabelian T) (p : T →* Perm Y)
    (inj : Function.Injective p) : 5 ≤ Nat.card Y := by
  by_contra! h
  letI := small_soluble (by omega : Nat.card Y ≤ 4)
  let b := (Finite.equivFin Y).permCongrHom
  have t := solvable_of_solvable_injective (f := b.toMonoidHom.comp p) (b.injective.comp inj)
  obtain ⟨x,y,q⟩ := na
  exact q (IsSimpleGroup.comm_iff_isSolvable.mpr t x y)

theorem index_five (na : Nonabelian T) [Finite T] (P : Subgroup T) (h : P ≠ ⊤) :
    5 ≤ P.index := by
  let p := MulAction.toPermHom T (T ⧸ P)
  have s : p.ker ≤ P := by
    simpa only [Subgroup.normalCore_eq_ker] using P.normalCore_le
  have i : Function.Injective p := (MonoidHom.ker_eq_bot_iff _).mp
    ((inferInstance : p.ker.Normal).eq_bot_or_eq_top.resolve_right
      (fun e => h (top_unique (e.ge.trans s))))
  rw [P.index_eq_card]
  exact degree na p i

end QIso.Supplement.Primitive
