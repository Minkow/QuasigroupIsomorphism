import Supplement.Index.RectangularMoves
import Supplement.ProjectiveLaw

/-!
# Lower bounds in the linear row

Take a two-by-(n-2) rectangle of transvections. If all its entries
acted trivially, they would be central. Adding one row to another
then contradicts nontriviality before passage to the central quotient.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Subgroup Module Recognition
universe u w
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V] {I : Type} (D : Basis I K V) (hi : 35 < finrank K V)
  {i j k l : I}

theorem visible [Nonempty I] (D : Basis (Bool ⊕ I) K V)
    {X : Type w} [MulAction (Special K V) X]
    (h : (MulAction.toPermHom (Special K V) X).ker ≤ center (Special K V)) :
    Root.Moves (array D hi) X := by
  let i := Classical.arbitrary I
  obtain ⟨g,_,l⟩ := rows hi D false
  by_contra n
  unfold Root.Moves at n
  push_neg at n
  have e : array D hi (!false) i 1 ∈ (MulAction.toPermHom (Special K V) X).ker :=
    Equiv.Perm.ext (n _ _ _)
  have t := l i 1
  rw [mem_center_iff.mp (h e) g,mul_inv_cancel_right] at t
  have z : array D hi false i 1 = 1 := mul_left_cancel (t.symm.trans (mul_one _).symm)
  exact nontrivial D hi _ z

include hi in
theorem degree {X : Type w} [Finite X]
    (ρ : Projectivization (⊤ : Subgroup (V ≃ₗ[K] V)) →* Equiv.Perm X)
    (inj : Function.Injective ρ) :
    Nat.card K ^ (finrank K V - 3) ≤ Nat.card X ∧
    (Nat.card K = 2 → 3 * (2 ^ (finrank K V - 2) - 1) ≤ Nat.card X) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let m := finrank K V - 2
  have a : 5 ≤ Nat.card (Fin m) := by rw [Nat.card_fin]; unfold m; omega
  letI : Nonempty (Fin m) := Nat.card_pos_iff.mp (by omega : 0 < Nat.card (Fin m)) |>.1
  let e : Fin (finrank K V) ≃ Bool ⊕ Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
    unfold m
    omega)
  let C := (finBasis K V).reindex e
  let T := Special K V
  let π := QuotientGroup.mk' (center T)
  letI := MulAction.compHom X (ρ.comp π)
  have c : (MulAction.toPermHom T X).ker ≤ center T := by
    intro g t
    have p : ρ (π g) = 1 := Equiv.Perm.ext fun x => DFunLike.congr_fun
      (MonoidHom.mem_ker.mp t) x
    exact (QuotientGroup.eq_one_iff g).mp (inj (p.trans (map_one _).symm))
  have d := Root.rectangle a (laws hi C) (central hi C) (columns hi C) (rows hi C) (visible hi C c)
  rw [Nat.card_fin] at d
  exact d

end QIso.Supplement.Index.Linear
