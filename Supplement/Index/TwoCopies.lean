import Supplement.Index.Column

/-!
# Two copies of a translation action

Suppose every nonzero square multiplier is implemented on X.
On the disjoint union of X with its twist by a primitive element,
all nonzero translations are conjugate. An odd power interchanges
the copies. The fixed point count on the union gives q ≤ 2d.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup
universe u v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {X : Type u}

namespace Linear

def doubled [AddAction K X] (a : K) : AddAction K (X ⊕ X) where
  vadd v := Sum.map (fun x => v +ᵥ x) (fun x => a*v +ᵥ x)
  zero_vadd x := by
    rcases x with x|x
    · exact congrArg Sum.inl (zero_vadd K x)
    exact congrArg Sum.inr (show (a*0) +ᵥ x = x by rw [mul_zero,zero_vadd])
  add_vadd u v x := by
    rcases x with x|x
    · exact congrArg Sum.inl (add_vadd u v x)
    exact congrArg Sum.inr (show a*(u+v) +ᵥ x = a*u +ᵥ a*v +ᵥ x by rw [mul_add,add_vadd])

theorem two_copies [Finite K] [Finite X] [AddAction K X]
    {x : X} (m : (1 : K) +ᵥ x ≠ x)
    (scale : ∀ c : K, c ≠ 0 → ∃ e : X ≃ X, ∀ t : K, ∀ z, e (t +ᵥ z) = (c^2*t) +ᵥ e z) :
    Nat.card K ≤ 2*Nat.card X := by
  obtain ⟨u,gen⟩ := IsCyclic.exists_monoid_generator (α := Kˣ)
  let a := u.val
  have nz : a ≠ 0 := u.ne_zero
  letI := doubled (X := X) a
  have mv : (1 : K) +ᵥ (Sum.inl x : X ⊕ X) ≠ Sum.inl x := fun e => m (Sum.inl.inj e)
  rw [two_mul,←Nat.card_sum]
  apply support_bound mv
  intro v nv
  obtain ⟨n,t⟩ := (Submonoid.mem_powers_iff _ _).mp (gen (Units.mk0 v nv))
  have val : v = a^n := by rw [show a = u.val from rfl,←Units.val_pow_eq_pow_val,t]; rfl
  obtain ⟨k,r|r⟩ := Nat.even_or_odd' n
  · obtain ⟨e,h⟩ := scale (a^k) (pow_ne_zero k nz)
    rw [r,Nat.mul_comm,pow_mul] at val
    refine ⟨e.sumCongr e,?_⟩
    rintro (z|z)
    · exact congrArg Sum.inl (show e ((1:K) +ᵥ z) = v +ᵥ e z by rw [h,mul_one,val])
    exact congrArg Sum.inr (show e ((a*1) +ᵥ z) = (a*v) +ᵥ e z by rw [h,mul_one,val,mul_comm])
  obtain ⟨e,h⟩ := scale (a^(k+1)) (pow_ne_zero _ nz)
  obtain ⟨f,l⟩ := scale (a^k) (pow_ne_zero _ nz)
  rw [r,pow_succ,Nat.mul_comm,pow_mul] at val
  refine ⟨(e.sumCongr f).trans (Equiv.sumComm X X),?_⟩
  rintro (z|z)
  · refine congrArg Sum.inr (show e ((1:K) +ᵥ z) = (a*v) +ᵥ e z from ?_)
    rw [h,mul_one,val,pow_succ a k,mul_pow,show (a^k)^2*a^2 = a*((a^k)^2*a) by ring]
  exact congrArg Sum.inl (show f ((a*1) +ᵥ z) = v +ᵥ f z by rw [l,mul_one,val])

end Linear
end QIso.Supplement.Index
