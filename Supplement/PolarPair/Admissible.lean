import Supplement.PolarPair.Transport

/-!
# The long-root coefficient

For the unmarked form admissibility is a semilinear equation.
For a quadratic marking the coefficient must vanish, including
when the polar form is alternating.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarPair
open Module Submodule Subgroup Recognition Isometry
open Polar hiding step
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {x y z w : V} {t d : K}
  {g h : V ≃ₗ[K] V} {H : Subgroup (V ≃ₗ[K] V)}

structure Admits (O : Model K V) (t : K) : Prop where
  equation : O.s.σ t = t * O.s.η
  marked : O.marked = true → t = 0

theorem admissible_zero (O : Model K V) : Admits O 0 :=
  ⟨by rw [map_zero,zero_mul],fun _ => rfl⟩

theorem Admits.fixed (a : Admits O t) : twist O * O.s.σ t = t := by
  rw [a.equation,mul_comm t,←mul_assoc,cancel,one_mul]

def shift (O : Model K V) (x : V) (t : K) (z : V) := z + (t * O.B x z) • x

theorem expansion (s : Singular O x) (t : K) (v w : V) :
    O.B (shift O x t v) (shift O x t w) = O.B v w +
      (O.s.σ t - t * O.s.η) * O.s.σ (O.B x v) * O.B x w := by
  unfold shift
  rw [O.B.add_left,O.B.scale_left,O.B.add,O.B.add,O.B.scale,O.B.scale,s.1,
    O.B.swap x v,O.twist,O.sign,map_mul]
  ring

theorem at_one_vector (s : Singular O x) (nz : O.B x z ≠ 0)
    (same : O.B (shift O x t z) (shift O x t z) = O.B z z)
    (quad : O.q (shift O x t z) = O.q z) : Admits O t := by
  rw [expansion s,add_eq_left] at same
  have n : O.s.σ (O.B x z) ≠ 0 := (map_ne_zero _).mpr nz
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp same).resolve_right nz)).resolve_right n),?_⟩
  intro m
  have n' : O.B z x ≠ 0 := fun h => nz (O.B.flip_zero h)
  rw [shift,(O.extra m).2.2,(O.extra m).2.1,s.2,mul_zero,add_zero,O.B.scale,add_eq_left] at quad
  exact (mul_eq_zero.mp ((mul_eq_zero.mp quad).resolve_right n')).resolve_right nz

theorem Long.admits (a : Long O x t g) (s : Singular O x) (n : x ≠ 0)
    (m : g ∈ fullGroup O) : Admits O t := by
  obtain ⟨z,r⟩ := O.unit n
  have b : O.B x z ≠ 0 := fun h => one_ne_zero (r.symm.trans (O.B.flip_zero h))
  apply at_one_vector s b
  · change O.B (z+_) (z+_) = _
    rw [←a, m.1]
  change O.q (z+_) = _
  rw [←a,m.2]

theorem Admits.realize [Finite V] (a : Admits O t) (s : Singular O x) :
    ∃ g ∈ fullGroup O, Long O x t g := by
  let f : V →ₗ[K] V := {
    toFun := shift O x t
    map_add' v w := by rw [shift,shift,shift,O.B.add,mul_add,add_smul]; abel
    map_smul' c v := by
      simp only [RingHom.id_apply,shift,O.B.scale,smul_add,smul_smul]
      rw [mul_left_comm] }
  have iso (v w : V) : O.B (f v) (f w) = O.B v w := by
    change O.B (shift O x t v) (shift O x t w) = _
    rw [expansion s,a.equation,sub_self,zero_mul,zero_mul,add_zero]
  have i : Function.Injective f := by
    intro v w e
    apply sub_eq_zero.mp
    apply O.B.reg
    intro y
    rw [O.B.sub_left,←iso v y,←iso w y,e,sub_self]
  let g := LinearEquiv.ofBijective f ⟨i,Finite.surjective_of_injective i⟩
  refine ⟨g,⟨iso,?_⟩,fun _ => rfl⟩
  intro v
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    change O.q (shift O x t v) = _
    rw [a.marked m,shift,zero_mul,zero_smul,add_zero]

end QIso.Supplement.PolarPair
