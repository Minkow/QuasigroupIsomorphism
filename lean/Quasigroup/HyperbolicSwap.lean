import Quasigroup.HyperbolicGroup
import Quasigroup.HyperbolicSchreier

/-! A signed interchange consists of three elementary moves. It centralizes every isometry fixing the four displayed vectors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

structure Across (s : Shape K) (a b x y : V I K) : Prop where
  left : Pair s a b
  right : Pair s x y
  ax : s.form a x = 0
  ay : s.form a y = 0
  bx : s.form b x = 0
  by' : s.form b y = 0

namespace Across
variable (p : Across s a b x y)

include p in
theorem reverse : Across s x y a b :=
  ⟨p.right,p.left,symm p.ax,symm p.bx,symm p.ay,symm p.by'⟩

include p in
theorem edge : Flat s a y := ⟨p.left.fst,p.right.snd,p.ay⟩

theorem atA : p.edge.aut a = a := p.edge.fix p.left.fst.polar (symm p.ay)

theorem atB : p.edge.aut b = b+y := by
  rw [Flat.eval,move,p.left.unit,p.by',map_one,neg_zero,one_smul,zero_smul,add_zero]

theorem atX : p.edge.aut x = x-a := by
  rw [Flat.eval,move,p.right.unit,p.ax,map_zero,neg_one_smul,zero_smul,add_zero,sub_eq_add_neg]

theorem atY : p.edge.aut y = y := p.edge.fix p.ay p.right.snd.polar

def swap := p.edge.aut * p.reverse.edge.aut⁻¹ * p.edge.aut

theorem first : p.swap a = x := by
  have e : p.reverse.edge.aut⁻¹ a = x+a := by
    apply p.reverse.edge.aut.injective
    rw [cancel,map_add,p.reverse.atA,p.reverse.atX]
    abel
  change p.edge.aut (p.reverse.edge.aut⁻¹ (p.edge.aut a)) = x
  rw [p.atA,e,map_add,p.atX,p.atA,sub_add_cancel]

theorem second : p.swap b = y := by
  change p.edge.aut (p.reverse.edge.aut⁻¹ (p.edge.aut b)) = y
  rw [p.atB,add_comm,← p.reverse.atB,cancel',p.atY]

theorem comm (e : Safe s g) (ha : g a = a) (hb : g b = b) (hx : g x = x) (hy : g y = y) :
    Commute g p.swap :=
  ((e.comm p.edge ha hy).mul_right (e.comm p.reverse.edge hx hb).inv_right).mul_right
    (e.comm p.edge ha hy)

theorem short (ha : Free s S a) (hb : Free s S b) (hx : Free s S x) (hy : Free s S y) :
    Short (roots s S) 3 p.swap :=
  ((Short.step (p.edge.root ha hy)).mul (Short.step
    (root_inv _ _ _ (p.reverse.edge.root hx hb)))).mul (.step (p.edge.root ha hy))

end Across

end QIso.Hyperbolic

