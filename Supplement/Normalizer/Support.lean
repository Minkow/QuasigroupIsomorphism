import Supplement.Normalizer.TwoPlanes
import Supplement.Normalizer.Implementers

/-!
# Bounding the abelianization of the full isometry group

Modulo the derived group, each small generator may be replaced by a
conjugate on the same support. An isometry supported on U fixes its
perpendicular pointwise, so its displacement is determined by a map
from a complement of that perpendicular into U.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Polar Subgroup
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (O : Model K V) (U : Submodule K V)

def supported : Subgroup (fullGroup O) where
  carrier := {g | ∀ x, delta g.val x ∈ U}
  one_mem' x := by change x - x ∈ U; rw [sub_self]; exact U.zero_mem
  mul_mem' {g h} a b x := by
    have m := U.add_mem (a (h.val x)) (b x)
    rwa [delta_apply,delta_apply,sub_add_sub_cancel] at m
  inv_mem' {g} a x := by
    have m := U.neg_mem (a (g.val.symm x))
    rwa [delta_apply,g.val.apply_symm_apply,neg_sub] at m

theorem support_fixes (g : supported O U) (x : V) (m : x ∈ perp O.B U) : g.val.val x = x :=
  fixed_of_orth g.val.property x (fun y => O.B.flip_zero (m _ (g.property y)))

variable [Finite K] [Finite V]

theorem support_bound :
    Nat.card (supported O U) ≤ Nat.card K ^ (finrank K U)^2 := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let L := perp O.B U
  obtain ⟨W,t⟩ := L.exists_isCompl
  have d : finrank K W = finrank K U := by
    have r := Submodule.finrank_add_eq_of_isCompl t.symm
    exact Nat.add_right_cancel (r.trans (codimension O.B U).symm)
  let j (g : supported O U) : W →ₗ[K] U :=
    ((delta g.val.val).codRestrict U g.property).comp W.subtype
  have i : Function.Injective j := by
    intro g h e
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    obtain ⟨y,m,z,n,rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ L ⊔ W by rw [t.sup_eq_top]; trivial)
    have eq : j g ⟨z,n⟩ = j h ⟨z,n⟩ := DFunLike.congr_fun e (⟨z,n⟩ : W)
    have k : g.val.val z - z = h.val.val z - z := congrArg Subtype.val eq
    rw [map_add,map_add,support_fixes O U g y m,support_fixes O U h y m,sub_left_inj.mp k]
  letI : Finite (W →ₗ[K] U) := Finite.of_injective (fun f : W →ₗ[K] U => fun x => f x)
    (fun _ _ e => LinearMap.ext (congrFun e))
  refine (Nat.card_le_card_of_injective _ i).trans_eq ?_
  rw [Module.natCard_eq_pow_finrank (K := K),Module.finrank_linearMap,d,sq]

end QIso.Supplement.Isometry
