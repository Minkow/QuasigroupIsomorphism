import Quasigroup.HyperbolicNull

/-! A root is specified by two perpendicular singular vectors. The scalar parameter can be absorbed into the second vector. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}

def move (s : Shape K) (u v z : V I K) :=
  z + s.σ (s.form u z) • v + (-s.form z v) • u

theorem move_add (s : Shape K) (u v x y : V I K) :
    move s u v (x+y) = move s u v x + move s u v y := by
  simp only [move,s.add_form,s.form_add,map_add,add_smul,neg_add]
  abel

theorem move_smul (s : Shape K) (u v : V I K) (t : K) (z : V I K) :
    move s u v (t • z) = t • move s u v z := by
  rw [move,move,scale',scale,map_mul,s.invol,← mul_neg,MulAction.mul_smul,MulAction.mul_smul,smul_add,smul_add]

theorem Flat.first (h : Flat s u v) (z : V I K) :
    s.form u (move s u v z) = s.form u z := by
  rw [move,s.add_form,s.add_form,scale',scale',h.fst.polar,h.perp,mul_zero,mul_zero,
    add_zero,add_zero]

theorem Flat.second (h : Flat s u v) (z : V I K) :
    s.form (move s u v z) v = s.form z v := by
  rw [move,s.form_add,s.form_add,scale,scale,h.snd.polar,h.perp,mul_zero,mul_zero,
    add_zero,add_zero]

theorem move_fix (ha : s.form u z = 0) (hb : s.form v z = 0) :
    move s u v z = z := by
  rw [move,ha,symm hb,map_zero,neg_zero,zero_smul,zero_smul,add_zero,add_zero]

theorem Flat.undo (h : Flat s u v) (z : V I K) : move s u (-v) (move s u v z) = z := by
  have e (x : V I K) : s.form x (-v) = -s.form x v := by
    simpa only [neg_one_smul,map_neg,map_one,neg_one_mul] using scale' s (-1) x v
  rw [move,h.first,e,h.second,move,smul_neg,neg_smul,neg_neg]
  abel

end QIso.Hyperbolic

