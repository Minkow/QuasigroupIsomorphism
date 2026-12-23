import Quasigroup.PlaneCount
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel

/-! For two commuting rotations of order two or three, their
difference is injective on its own image when the order is a unit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

theorem cancel {m : ℕ} (h : Nat.Coprime m (Nat.card M)) (e : m • v = 0) : v = 0 := by
  have q := (h.of_dvd_left (addOrderOf_dvd_iff_nsmul_eq_zero.mpr e)).eq_one_of_dvd
    (addOrderOf_dvd_natCard v)
  simpa only [one_smul] using
    (addOrderOf_dvd_iff_nsmul_eq_zero (x := v)).mp (show addOrderOf v ∣ 1 by rw [q])

theorem diff_inj {a b : End M} (e : ∀ v, a v = b v → v = 0) :
    Function.Injective ⇑(a-b) := by
  intro x y p
  apply sub_eq_zero.mp
  apply e
  apply sub_eq_zero.mp
  change (a-b) (x-y) = 0
  rw [map_sub,p,sub_self]

variable {b c : End M}

theorem square_zero (p : b*b = 1) (m : b v = 0) : v = 0 := by
  change (1 : End M) v = 0
  rw [←p]
  exact (congrArg b m).trans (map_zero _)

theorem cube_zero (p : b*b*b = 1) (m : b (b v) = 0) : v = 0 := by
  change (1 : End M) v = 0
  rw [←p,mul_assoc]
  exact (congrArg b m).trans (map_zero _)

theorem pure_two (h : Nat.Coprime 2 (Nat.card M)) (p : b*b = 1) (q : c*c = 1)
    (e : Commute b c) : separate b c := by
  intro x eq
  have z : (b+c)*(b-c) = 0 := by rw [←e.mul_self_sub_mul_self_eq,p,q,sub_self]
  have k : b ((b-c) x) + c ((b-c) x) = 0 := congrArg (fun f : End M => f x) z
  rw [←eq,←two_nsmul] at k
  exact square_zero p (cancel h k)

theorem cubes (e : Commute b c) :
    (b*b+b*c+c*c)*(b-c) = b*b*b-c*c*c := by
  rw [add_mul,add_mul,mul_sub,mul_sub,mul_sub,mul_assoc b c b,←e.eq,
    ←mul_assoc b b c,mul_assoc c c b,←e.eq,←mul_assoc c b c,←e.eq]
  abel

theorem pure_three (h : Nat.Coprime 3 (Nat.card M)) (p : b*b*b = 1) (q : c*c*c = 1)
    (e : Commute b c) : separate b c := by
  intro x eq
  let v := (b-c) x
  have z : (b*b+b*c+c*c)*(b-c) = 0 := by rw [cubes e,p,q,sub_self]
  have k : b (b v)+b (c v)+c (c v) = 0 := congrArg (fun f : End M => f x) z
  have t : b (c v) = c (b v) := congrArg (fun f : End M => f v) e.eq
  have f : c (c v) = b (b v) := by rw [←show b v = c v from eq,←t,←eq]
  rw [f,←show b v = c v from eq,add_assoc,←three_nsmul] at k
  exact cube_zero p (cancel h k)

end QIso.Planes
