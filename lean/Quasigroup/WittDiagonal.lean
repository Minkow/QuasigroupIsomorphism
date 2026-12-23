import Quasigroup.WittModel

/-! Use one norm function for marked and unmarked forms. Ratios of nonzero diagonal values lie in the fixed field, even for an unnormalized symmetry scalar. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Model
variable (O : Model K X)

def N (x : X) : K := if O.marked then O.q x else O.B x x

theorem vanishes {x : X} (e : O.N x = 0) : O.B x x = 0 ∧ O.q x = 0 := by
  cases t : O.marked with
  | false =>
    simp only [N,t,Bool.false_eq_true,if_false] at e
    exact ⟨e,by rw [(O.plain t).1]; rfl⟩
  | true =>
    simp only [N,t,if_true] at e
    exact ⟨by rw [O.self t,e,mul_zero],e⟩

theorem homogeneous (a : K) (x : X) : O.N (a • x) = O.s.σ a * a * O.N x := by
  unfold N
  split
  · rename_i t
    rw [(O.extra t).1.identity,(O.extra t).2.1]
  rw [O.B.scale_left,O.B.scale,O.twist,mul_assoc]

theorem orthogonal {x y : X} (t : O.B x y = 0) : O.N (x+y) = O.N x + O.N y := by
  unfold N
  split
  · rename_i r
    rw [(O.extra r).2.2,t,add_zero]
  rw [O.B.add_left,O.B.add,O.B.add,t,O.B.flip_zero t,add_zero,zero_add]

theorem eigen (x : X) : -O.s.η * O.s.σ (O.N x) = O.N x := by
  unfold N
  split
  · rename_i r
    rw [(O.extra r).1.identity,(O.extra r).1.eta,neg_neg,one_mul]
  rw [←O.sign,←O.twist]
  exact (O.B.swap x x).symm

theorem ratio (x y : X) : O.s.σ (O.N x / O.N y) = O.N x / O.N y := by
  have h : -O.s.η ≠ 0 := neg_ne_zero.mpr (left_ne_zero_of_mul_eq_one O.s.norm)
  rw [map_div₀,←mul_div_mul_left _ _ h,O.eigen,O.eigen]

theorem join {x y z : X} (xy : O.B x y = 0) (xz : O.B x z = 0) (yz : O.B y z = 0)
    {a b : K} (e : O.s.σ a = a) (f : O.s.σ b = b) :
    O.N (a•x+b•y+z) = a*a*O.N x + b*b*O.N y + O.N z := by
  rw [O.orthogonal (x := a•x+b•y) (y := z) (by
    rw [O.B.add_left,O.B.scale_left,O.B.scale_left,xz,yz,mul_zero,mul_zero,add_zero])]
  rw [O.orthogonal (x := a•x) (y := b•y) (by
    rw [O.B.scale_left,O.B.scale,xy,mul_zero,mul_zero]),O.homogeneous,O.homogeneous,e,f]

end Model

end QIso.Polar

