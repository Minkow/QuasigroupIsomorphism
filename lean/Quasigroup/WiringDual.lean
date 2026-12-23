import Quasigroup.WiringComplete

/-! A primal variable and its dual carry the ordinary and contragredient actions, with the same order and the same prime. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
namespace Copies

def dual (B : Axis.{u}) : Axis.{u} := by
  letI : Finite (B.V →+ ZMod B.p) := Finite.of_equiv _ Shifts.coordinates
  exact ⟨B.V →+ ZMod B.p,B.p,B.prime,fun x => by
    rw [← Nat.cast_smul_eq_nsmul (ZMod B.p),ZMod.natCast_self,zero_smul]⟩

theorem dual_order (B : Axis.{u}) : Nat.card (dual B).V = Nat.card B.V := by
  letI : Fintype B.V := Fintype.ofFinite _
  letI : Fintype (dual B).V := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  letI : Fintype (B.V →+ ZMod B.p) := inferInstanceAs (Fintype (dual B).V)
  exact Shifts.row_count (n := B.p) (A := B.V)

def oriented (B : Axis.{u}) : Bool → Axis.{u}
  | false => B
  | true => dual B

theorem order (B : Axis.{u}) (d : Bool) :
    Nat.card (oriented B d).V = Nat.card B.V := by
  cases d
  · rfl
  exact dual_order B

theorem characteristic (B : Axis.{u}) (d : Bool) : (oriented B d).p = B.p := by
  cases d <;> rfl

def contragredient (B : Axis.{u}) : AddAut B.V →* AddAut (dual B).V where
  toFun := Thinning.dualMap B.p
  map_one' := AddEquiv.ext fun _ => AddMonoidHom.ext fun _ => rfl
  map_mul' _ _ := AddEquiv.ext fun _ => AddMonoidHom.ext fun _ => rfl

def value (B : Axis.{u}) (x : B.V) (f : (dual B).V) := (show B.V →+ ZMod B.p from f) x

theorem evaluate (B : Axis.{u}) (g : AddAut B.V) (x : B.V) (f : (dual B).V) :
    value B (g x) (contragredient B g f) = value B x f :=
  Cluster.square g (AddEquiv.refl _) _ _

theorem determines (B : Axis.{u}) (g : AddAut B.V) (u : AddAut (dual B).V)
    (h : ∀ x f, value B (g x) (u f) = value B x f) :
    u = contragredient B g := by
  refine AddEquiv.ext fun f => AddMonoidHom.ext fun y => ?_
  obtain ⟨x,rfl⟩ := g.surjective y
  exact (h x f).trans (evaluate B g x f).symm

def orientedAction (B : Axis.{u}) : (d : Bool) → AddAut B.V →* AddAut (oriented B d).V
  | false => MonoidHom.id _
  | true => contragredient B

end Copies
end QIso.Wiring

