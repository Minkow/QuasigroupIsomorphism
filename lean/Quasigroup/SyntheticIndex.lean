import Quasigroup.SyntheticHomogeneous
import Quasigroup.SyntheticProjectionList

/-! Represent vectors by affine points and scalars by a single axis. Field and vector operations can be read through these bijections. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Synthetic
open Finset Rank

variable {P : Space} {a b c d e f g u v w x y z : P.X} {S T : Finset P.X}
variable {h : Horizon P} {i j k l o r s t i' j' k' l' o' r' s' t' : Pt h}
  {p q : Dir h}
variable {F G J : Equiv.Perm (Pt h)}

namespace Vec
variable {U V W : Vec h}
open Submodule
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 760000

abbrev AxisLine (o : Pt h) (p : Dir h) := {i : Pt h // On o.val p.val i.val}

def label (o : Pt h) (p : Dir h) (A : K h) : AxisLine o p :=
  ⟨evalAt o (A • axis p),(radial o).mpr ⟨A,(position_eval o _).symm⟩⟩

theorem label_exact (o : Pt h) (p : Dir h) (A : K h) :
    position o (label o p A).val = A • axis p := position_eval _ _

theorem label_bijective (o : Pt h) (p : Dir h) : Function.Bijective (label o p) := by
  constructor
  · intro A B e
    have u := congrArg (fun i => position o i.val) e
    change position o (label o p A).val = position o (label o p B).val at u
    rw [label_exact,label_exact] at u
    exact sub_eq_zero.mp (kill (axis_ne p)
      (show (A-B) • axis p = 0 by rw [sub_smul,u,sub_self]))
  intro i
  obtain ⟨A,x⟩ := (radial o).mp i.property
  exact ⟨A,Subtype.ext ((position o).injective ((label_exact o p A).trans x))⟩

theorem label_add (o : Pt h) (p : Dir h) (A B : K h) :
    (label o p (A+B)).val = act (position o (label o p A).val) (label o p B).val := by
  rw [label_exact]
  change evalAt o ((A+B) • axis p) = _
  rw [add_smul]
  rfl

theorem label_mul (o : Pt h) (p : Dir h) (A B : K h) :
    (label o p (A*B)).val = evalAt o (A • position o (label o p B).val) := by
  rw [label_exact]
  change evalAt o ((A*B) • axis p) = _
  rw [mul_smul]

theorem small (o : Pt h) (p : Dir h) :
    Nat.card (K h) ≤ Nat.card (Vec h) ∧ Nat.card (Vec h) ≤ Fintype.card P.X := by
  rw [Nat.card_congr (evalAt o)]
  have f : Function.Injective (fun A => (label o p A).val) :=
    fun _ _ e => (label_bijective o p).1 (Subtype.ext e)
  exact ⟨Nat.card_le_card_of_injective _ f,
    (Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun a => a ∉ h.H))).trans_eq
      (Nat.card_eq_fintype_card)⟩

end Vec

end QIso.Geometry.Synthetic

