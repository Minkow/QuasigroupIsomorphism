import Quasigroup.DoublingPair

/-! The contragredient diagonal preserves evaluation and its symmetrization. The representing matrix determines the original map. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Doubling
open Module Congruence Glue Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

def acting (p : ℕ) [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X] :
    AddAut X →* End (ZMod p) (D p X) where
  toFun a := (a.prodCongr (Cluster.act a (AddEquiv.refl (ZMod p)))).toAddMonoidHom.toZModLinearMap p
  map_one' := by
    apply LinearMap.ext
    intro z
    exact Prod.ext rfl (AddMonoidHom.ext fun _ => rfl)
  map_mul' a b := by
    apply LinearMap.ext
    intro z
    exact Prod.ext rfl (AddMonoidHom.ext fun _ => rfl)

def embed (p : ℕ) [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X] :
    AddAut X →* (End (ZMod p) (D p X))ˣ := (acting p).toHomUnits

theorem first (a : AddAut X) (z : D p X) :
    ((embed p a).val z).1 = a z.1 := rfl

theorem second (a : AddAut X) (z : D p X) (x : X) :
    ((embed p a).val z).2 (a x) = z.2 x := Cluster.square a (AddEquiv.refl _) _ _

theorem injective : Function.Injective (embed (X := X) p) := by
  intro a b h
  exact AddEquiv.ext fun x => congrArg Prod.fst (LinearMap.congr_fun (congrArg Units.val h) (x,0))

theorem preserves (a : AddAut X) (z w : D p X) :
    E p X z w = E p X ((embed p a).val z) ((embed p a).val w) :=
  (second a w z.1).symm

theorem isometry [Finite X] (a : AddAut X) : (J p X).keeps (embed p a) := by
  intro z w
  exact congrArg₂ (·+·) (preserves a z w).symm (preserves a w z).symm

end QIso.Doubling

