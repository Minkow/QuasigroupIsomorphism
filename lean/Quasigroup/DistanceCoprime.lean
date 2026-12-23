import Quasigroup.DistanceDegree
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.OrderOfElement

/-! A bounded-degree phase with values modulo m ignores directions of order coprime to m. This works for all finite additive degrees. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}

theorem disjoint (h : m.Coprime n) {x : X} (v : m • x = 0) (w : n • x = 0) : x = 0 := by
  have e := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero v)
    (addOrderOf_dvd_of_nsmul_eq_zero w)
  rw [h.gcd_eq_one,addOrderOf_dvd_iff_nsmul_eq_zero,one_smul] at e
  exact e

namespace Degree

theorem avoid {q : X → ZMod m} (u : Degree a q) (h : m.Coprime n)
    {y : X} (w : n • y = 0) (x : X) : q (x+y) = q x := by
  induction a generalizing q with
  | zero => exact u x y
  | succ a ih =>
    have e (z : X) : q (z+y)-q z = q (x+y)-q x := by
      have r := ih (u (z-x))
      have t : q (z+y)-q (x+y) = q z-q x := by
        simpa only [fwdDiff,add_right_comm x y (z-x),show x+(z-x) = z by abel] using r
      calc
        _ = q (z+y)-q (x+y)-(q z-q x)+(q (x+y)-q x) := by abel
        _ = _ := by rw [t,sub_self,zero_add]
    have b (k : ℕ) : q (x+k • y)-q x = k • (q (x+y)-q x) := by
      induction k with
      | zero => simp
      | succ k hk =>
        rw [succ_nsmul,succ_nsmul,← add_assoc,← hk]
        have t := e (x+k • y)
        rw [← t]
        abel
    apply sub_eq_zero.mp
    apply disjoint h
    · rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
    rw [← b,w,add_zero,sub_self]

variable {S : Type w} [CommRing S] {A : Type t} [AddCommGroup A]

theorem map (u : Degree a f) (c : R →+* S) : Degree a (fun x => c (f x)) := by
  induction a generalizing f with
  | zero =>
    intro x h
    dsimp only
    rw [u x h]
  | succ a ih =>
    intro h
    simpa only [fwdDiff,map_sub] using ih (u h)

theorem affine (u : Degree a f) (v : A →+ X) (x : X) :
    Degree a (fun y => f (x+v y)) := by
  induction a generalizing f with
  | zero => exact fun _ _ => u.zero _ _
  | succ a ih =>
    intro h
    have b : fwdDiff h (fun y => f (x+v y)) =
        fun y => fwdDiff (v h) f (x+v y) := by
      funext y
      simp only [fwdDiff,map_add,← add_assoc]
    rw [b]
    exact ih (u (v h))

end Degree

end QIso.Distance

