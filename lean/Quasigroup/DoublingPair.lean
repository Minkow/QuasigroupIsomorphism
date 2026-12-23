import Quasigroup.IsometricCongruence
import Quasigroup.ClusterRename
import Quasigroup.CyclicDual
import Quasigroup.ReplyPullback

/-! The ordered evaluation form restores the two distinguished summands even in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Doubling
open Module Congruence Glue Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]

abbrev D (p : ℕ) (X : Type u) [AddCommGroup X] := X × (X →+ ZMod p)

abbrev Form (p : ℕ) (X : Type u) [AddCommGroup X] [Module (ZMod p) X] :=
  LinearMap.BilinForm (ZMod p) (D p X)

def linear (p : ℕ) [Fact p.Prime] {X : Type u} [AddCommGroup X] [Module (ZMod p) X]
    (L : X →+ X) : Form p X :=
  LinearMap.mk₂ _ (fun z w : D p X => w.2 (L z.1))
    (fun _ _ _ => by dsimp only [Prod.fst_add]; rw [map_add,map_add])
    (fun a z w => by change w.2 (L (a • z.1)) = _; rw [ZMod.map_smul,ZMod.map_smul])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def primal (B : X →+ X →+ ZMod p) : Form p X :=
  LinearMap.mk₂ _ (fun z w : D p X => B z.1 w.1)
    (fun _ _ _ => by dsimp only [Prod.fst_add]; rw [map_add]; rfl)
    (fun a z w => by change B (a • z.1) w.1 = _; rw [ZMod.map_smul]; rfl)
    (fun z _ _ => map_add (B z.1) _ _) (fun _ z _ => ZMod.map_smul (B z.1) _ _)

def E (p : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X] [Module (ZMod p) X] : Form p X :=
  linear p (AddMonoidHom.id X)

theorem eval (z w : D p X) : E p X z w = w.2 z.1 := rfl

variable [Finite X]

theorem separates {x y : X} (h : ∀ f : X →+ ZMod p, f x = f y) : x = y := by
  apply AddChar.doubleDualEmb_injective
  ext χ
  change χ x = χ y
  rw [← Shifts.eval_row (n := p) χ x,h,Shifts.eval_row]

def J (p : ℕ) [Fact p.Prime] (X : Type u) [AddCommGroup X] [Module (ZMod p) X] [Finite X] :
    Pairing (ZMod p) (D p X) where
  form := E p X + (E p X).flip
  sym := ⟨fun z w => add_comm (w.2 z.1) (z.2 w.1)⟩
  reg := by
    intro z hz
    change ∀ w : D p X, w.2 z.1 + z.2 w.1 = 0 at hz
    refine Prod.ext (separates (p := p) fun f => ?_) (AddMonoidHom.ext fun x => ?_)
    · simpa using hz (0,f)
    simpa using hz (x,0)

theorem size :
    Nat.card (D p X) = Nat.card X ^ 2 := by
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype (X →+ ZMod p) := Fintype.ofEquiv _ Shifts.coordinates
  rw [Nat.card_prod,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Shifts.row_count,sq]

theorem finiteD : Finite (D p X) := by
  haveI : Finite (X →+ ZMod p) := Finite.of_equiv _ Shifts.coordinates
  infer_instance

end QIso.Doubling

