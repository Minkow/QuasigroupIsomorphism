import Quasigroup.PlanePure

/-! A primitive cube-root operator over an arbitrary abelian group.
Commuting order-three operators split over its three rotations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {D : Type w} {M : Type z} [AddCommGroup M]
    {a : D → End M} {r : K → End M} {v : M}

inductive Hue where | id | pos | neg

def hue (u : End M) : Hue → End M
  | .id => 1
  | .pos => u
  | .neg => u*u

structure Root (u : End M) : Prop where
  third : u*u*u = 1
  sum : u*u+u+1 = 0

namespace Root
variable {u : End M} (h : Root u)
include h

theorem no_fix (p : Nat.Coprime 3 (Nat.card M)) (e : u v = v) : v = 0 := by
  have t : u (u v)+u v+v = 0 := congrArg (fun a : End M => a v) h.sum
  rw [e,e,add_assoc,←three_nsmul] at t
  exact cancel p t

theorem distinct (p : Nat.Coprime 3 (Nat.card M)) (k l : Hue) (d : k ≠ l) :
    Function.Injective ⇑(hue u k - hue u l) := by
  have first (x : M) (eq : u (u x) = x) : x = 0 := by
    have b : u (u (u x)) = x := congrArg (fun f : End M => f x) h.third
    rw [eq] at b
    exact h.no_fix p b
  have second (x : M) (eq : u (u x) = u x) : x = 0 :=
    cube_zero h.third (eq.trans (h.no_fix p eq))
  apply diff_inj
  cases k <;> cases l
  · exact False.elim (d rfl)
  · exact fun _ e => h.no_fix p e.symm
  · exact fun _ e => first _ e.symm
  · exact fun _ e => h.no_fix p e
  · exact False.elim (d rfl)
  · exact fun _ e => second _ e.symm
  · exact first
  · exact second
  exact False.elim (d rfl)

theorem split {t : End M} (q : t*t*t = 1) (e : Commute t u) :
    (t-u*u)*(t-u)*(t-1) = 0 := by
  have k := h.sum
  have s : t*(u*u) + t*u = -t := by
    rw [←mul_add,eq_neg_of_add_eq_zero_left k,mul_neg,mul_one]
  have f : (t-u*u)*(t-u) = t*t+t*1+1*1 := by
    rw [mul_sub,sub_mul,sub_mul,h.third,←(e.mul_right e).eq,mul_one,one_mul]
    calc
      _ = t*t-(t*(u*u)+t*u)+1 := by abel
      _ = _ := by rw [s,sub_neg_eq_add]
  rw [f,cubes (Commute.one_right _),q,one_mul,one_mul,sub_self]

omit h in
theorem commutes {t : End M} (p : Commute t u) (k : Hue) : Commute t (hue u k) := by
  cases k
  · exact Commute.one_right _
  · exact p
  exact p.mul_right p

theorem spectrum (p : Nat.Coprime 3 (Nat.card M))
    (e : ∀ i j, Commute (a i) (a j)) (q : ∀ i, a i*a i*a i = 1)
    (f : ∀ i, Commute (a i) u) : Spectrum a (hue u) where
  axes := e
  scalars k l := commutes (commutes (Commute.refl u) k).symm l
  mixed i := commutes (f i)
  apart := h.distinct p
  split i := by
    refine ⟨[.id,.pos,.neg],fun x => ?_⟩
    exact congrArg (fun g : End M => g x) (h.split (q i) (f i))

end Root

end QIso.Planes
