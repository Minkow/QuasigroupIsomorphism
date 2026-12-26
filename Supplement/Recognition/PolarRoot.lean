import Supplement.Recognition.Frames

/-!
# A root element on a totally singular two-space

The involution acts on the first variable. The second coefficient
therefore uses the conjugate of the shape parameter. In a marked
space we check the quadratic value separately, even in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (O : Model K V) (x z : V)

def step (v : V) : V :=
  O.B x v • z + (O.s.σ O.s.η * O.B z v) • x

theorem step_add (v t : V) : step O x z (v+t) = step O x z v + step O x z t := by
  unfold step
  rw [O.B.add,O.B.add,mul_add,add_smul,add_smul]
  abel

theorem step_scale (a : K) (v : V) : step O x z (a • v) = a • step O x z v := by
  unfold step
  rw [O.B.scale,O.B.scale,smul_add,smul_smul,smul_smul,mul_left_comm _ a]

theorem step_sum (w v : V) : step O x (w+z) v = step O x w v + step O x z v := by
  unfold step
  rw [O.B.add_left,smul_add,mul_add,add_smul]
  abel

theorem step_move (g : fullGroup O) (v : V) :
    g.val (step O x z v) = step O (g.val x) (g.val z) (g.val v) := by
  unfold step
  rw [map_add,map_smul,map_smul,g.property.1,g.property.1]

theorem step_zero {v : V} (h : O.B x v = 0) (k : O.B z v = 0) : step O x z v = 0 := by
  rw [step,h,k,mul_zero,zero_smul,zero_smul,add_zero]

theorem step_orth {u : V} (h : O.B u x = 0) (k : O.B u z = 0) (v : V) :
    O.B u (step O x z v) = 0 := by
  rw [step,O.B.add,O.B.scale,O.B.scale,h,k,mul_zero,mul_zero,zero_add]

theorem step_skew (v w : V) : O.B (step O x z v) w + O.B v (step O x z w) = 0 := by
  unfold step
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,O.B.add,O.B.scale,O.B.scale,
    O.B.swap x v,O.B.swap z v,O.twist,O.sign,map_mul,O.s.invol]
  linear_combination -(O.B z w * O.s.σ (O.B x v)) * O.s.norm

variable {O x z} (s : Singular O x) (t : Singular O z) (h : O.B x z = 0)
include s t h

theorem step_iso (v w : V) :
    O.B (v+step O x z v) (w+step O x z w) = O.B v w := by
  have a := step_orth O x z s.1 h w
  have b := step_orth O x z (O.B.flip_zero h) t.1 w
  have k : O.B (step O x z v) (step O x z w) = 0 :=
    O.B.flip_zero (step_orth O x z (O.B.flip_zero a) (O.B.flip_zero b) v)
  rw [O.B.add_left,O.B.add,O.B.add,k,add_zero,add_assoc,add_comm (O.B v (step O x z w)),
    step_skew,add_zero]

theorem step_quad (v : V) : O.q (v + step O x z v) = O.q v := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    have k := (O.extra m).1
    have a : Singular O (step O x z v) := (t.scale _).add (s.scale _) (by
      rw [O.B.scale,O.B.scale_left,O.B.flip_zero h,mul_zero,mul_zero])
    rw [(O.extra m).2.2,a.2,add_zero,step,O.B.add,O.B.scale,O.B.scale,
      O.B.swap x v,O.B.swap z v,O.twist,O.sign,k.eta,k.identity,k.identity,k.identity]
    ring

theorem root [Finite V] : ∃ g : fullGroup O, ∀ v, g.val v = v + step O x z v := by
  let f : V →ₗ[K] V := {
    toFun v := v + step O x z v
    map_add' v w := by rw [step_add]; abel
    map_smul' a v := by rw [step_scale,smul_add]; rfl }
  have i : Function.Injective f := by
    intro v w e
    apply sub_eq_zero.mp
    apply O.B.reg
    intro y
    rw [O.B.sub_left,←step_iso s t h v y,←step_iso s t h w y]
    exact sub_eq_zero.mpr (congrArg (fun u => O.B u (f y)) e)
  let g := LinearEquiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩
  exact ⟨⟨g,step_iso s t h,step_quad s t h⟩,fun _ => rfl⟩

end QIso.Supplement.Recognition
