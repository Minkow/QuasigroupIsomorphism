import Quasigroup.PrimeMean

/-! Two elementary averages. One projects onto the fixed space,
the other projects equivariantly onto an invariant subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
universe u v w t
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W]
    {I : Type u} [Fintype I]

variable {G : Type t} [Group G] [Fintype G]

structure Motion (G V : Type*) [Group G] [AddCommGroup V] where
  move : G → AddMonoid.End V
  one : ∀ x, move 1 x = x
  mul : ∀ g h x, move (g*h) x = move g (move h x)

namespace Motion
variable (T : Motion G V) (good : ¬ p ∣ Nat.card G)

def central (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] : V →+ V :=
  AddMonoidHom.mk' (fun v => mean p (fun g => T.move g v))
    (fun v w => by simp only [map_add]; exact add_mean _ _)

theorem central_fixed (g : G) (v : V) :
    T.move g (T.central p v) = T.central p v := by
  change T.move g (mean p _) = _
  rw [map_mean]
  simp only [←T.mul]
  exact reindex_mean (fun h => T.move h v) (Equiv.mulLeft g)

theorem central_const (g : G) (v : V) :
    T.central p (T.move g v) = T.central p v := by
  change mean p (fun h => T.move h (T.move g v)) = _
  simp only [←T.mul]
  exact reindex_mean (fun h => T.move h v) (Equiv.mulRight g)

include good in
theorem central_same {v : V} (h : ∀ g, T.move g v = v) : T.central p v = v := by
  change mean p (fun g => T.move g v) = _
  simp only [h,const_mean good]

variable {U : AddSubgroup V}

def averaged (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (U : AddSubgroup V) : V →+ V :=
  let f := (projection p U).f
  AddMonoidHom.mk' (fun x => mean p (fun g => T.move g (f (T.move g⁻¹ x))))
    (fun v w => by simp only [map_add]; exact add_mean _ _)

theorem equivariant (g : G) (v : V) :
    T.averaged p U (T.move g v) = T.move g (T.averaged p U v) := by
  let f := (projection p U).f
  let W := fun h => T.move h (f (T.move h⁻¹ (T.move g v)))
  change mean p W = T.move g (mean p (fun h => T.move h (f (T.move h⁻¹ v))))
  rw [←reindex_mean W (Equiv.mulLeft g),map_mean]
  simp only [W,show ∀ i : G, Equiv.mulLeft g i = g*i from fun _ => rfl,mul_inv_rev,←T.mul,mul_assoc,inv_mul_cancel,mul_one]

def retract (U : AddSubgroup V) (stable : ∀ g, ∀ x ∈ U, T.move g x ∈ U)
    (good : ¬ p ∣ Nat.card G) : Retract U where
  f := T.averaged p U
  into x := mean_mem U (fun g => stable _ _ ((projection p U).into _))
  same := by
    intro x hx
    change mean p (fun g => T.move g ((projection p U).f (T.move g⁻¹ x))) = _
    simp only [(projection p U).same _ (stable _ _ hx),←T.mul,mul_inv_cancel,T.one,
      const_mean good]

end Motion
end QIso.Coefficient
