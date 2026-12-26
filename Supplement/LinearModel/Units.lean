import Supplement.LinearModel.Parallel

/-!
# Relations between root displacements

With the parallel products zero, every root displacement is additive
in the field parameter. The group commutator relation becomes the
matrix-unit bracket without higher-order terms.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open Matrix Subgroup BlockTest Steinberg Commuting
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {V : Type v} [AddCommGroup V] {G : Type w} [Group G] {i j k l : N}
variable {R : SpecialLinearGroup N K →* Ops V} {x y : SpecialLinearGroup N K}

def dx (R : SpecialLinearGroup N K →* Ops V) (ij : i ≠ j) (a : K) : Ops V :=
  diff R (move K ij a)

theorem dx_eval (ij : i ≠ j) (a : K) (v : V) :
    dx R ij a v = R (move K ij a) v - v := rfl

namespace ParallelZero
variable (z : ParallelZero R)
include z

theorem prod (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k) (a b : K) :
    dx R ij a * dx R kl b = 0 := z ij kl il jk a b

theorem kill (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k) (a b : K) (v : V) :
    dx R ij a (dx R kl b v) = 0 := DFunLike.congr_fun (z.prod ij kl il jk a b) v

theorem absorb (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k) (a b : K) :
    dx R ij a * R (move K kl b) = dx R ij a := by
  have e : dx R ij a * (R (move K kl b)-1) = 0 := z.prod ij kl il jk a b
  rwa [mul_sub,mul_one,sub_eq_zero] at e

theorem plus (ij : i ≠ j) (a b : K) :
    dx R ij (a+b) = dx R ij a + dx R ij b := by
  have e := z.absorb ij ij ij ij.symm a b
  change (R (move K ij a)-1)*_ = _ at e
  rw [sub_mul,one_mul,←map_mul,add_move] at e
  unfold dx diff at e ⊢
  rw [←e]
  abel

theorem bracket (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : K) :
    dx R ij a * dx R jk b = dx R ik (a*b) + dx R jk b * dx R ij a := by
  have t := across ik ij jk a b
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul] at t
  have v : R (move K ij a) * R (move K jk b) =
      dx R ik (a*b) + R (move K jk b) * R (move K ij a) := by
    rw [←map_mul,t,map_mul,map_mul,
      show R (move K ik (a*b)) = dx R ik (a*b)+1 from (sub_add_cancel _ _).symm,
      add_mul,one_mul,z.absorb ik jk ik jk.symm,add_mul,z.absorb ik ij ij ik.symm]
  unfold dx diff at v ⊢
  rw [sub_mul,mul_sub,one_mul,mul_one,sub_mul,mul_sub,one_mul,mul_one,v]
  abel

theorem chain (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (a b : K) (v : V) :
    dx R ij a (dx R jk b v) = dx R ik (a*b) v + dx R jk b (dx R ij a v) :=
  DFunLike.congr_fun (z.bracket ij jk ik a b) v

end ParallelZero
end QIso.Supplement.LinearModel
