import Supplement.PolarModel.Center

/-!
# Canonical lifts of elements killed by p

Write m for the order of the scalar field. If the projection of g
has p-th power one then g^m is central and (g^p)^m = g^p. Removing
g^m gives the unique lift killed by p. In particular commuting
elements have commuting lifts.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarModel
open Module Subgroup
universe v
variable {G V D : Type v} [Group G] [AddCommGroup V] [Field D] [Module D V]
  {ρ : G →* AddAut V} {p : ℕ}
variable {J : Type v} [Group J] {π : G →* J} {x y : G}

structure Cover (π : G →* J) (p : ℕ) : Prop where
  onto : Function.Surjective π
  kernel : π.ker = center G
  scalar : ∃ m, p ∣ m ∧ ∀ z ∈ center G, z ^ m = z

theorem projection [Nontrivial V] [Finite D] (p : ℕ) [CharP D p]
    (faith : Function.Injective ρ) (d : Dense ρ D) (e : (G ⧸ center G) ≃* J) :
    Cover (e.toMonoidHom.comp (QuotientGroup.mk' (center G))) p := by
  letI := Fintype.ofFinite D
  refine ⟨e.surjective.comp (QuotientGroup.mk'_surjective _),?_,Nat.card D,?_,
    fun _ z => center_power faith d z⟩
  · ext x
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,map_eq_one_iff e e.injective]
    exact QuotientGroup.eq_one_iff x
  rw [Nat.card_eq_fintype_card]
  exact (CharP.cast_eq_zero_iff D p _).mp (FiniteField.cast_card_eq_zero D)

namespace Cover
variable (c : Cover π p)
include c

theorem central (h : π x = 1) : x ∈ center G :=
  c.kernel ▸ MonoidHom.mem_ker.mpr h

theorem lift (s : J) (h : s ^ p = 1) : ∃ g, π g = s ∧ g^p = 1 := by
  obtain ⟨a,rfl⟩ := c.onto s
  obtain ⟨m,⟨k,t⟩,z⟩ := c.scalar
  have e : π (a^m) = 1 := by rw [map_pow,t,pow_mul,h,one_pow]
  have b : (a^m)^p = a^p := by
    rw [←pow_mul,mul_comm,pow_mul,z _ (c.central (by rwa [map_pow]))]
  refine ⟨a * (a^m)⁻¹,by rw [map_mul,map_inv,e,inv_one,mul_one],?_⟩
  rw [((Commute.refl a).pow_right m).inv_right.mul_pow,inv_pow,b,mul_inv_cancel]

theorem unique (a : x ^ p = 1) (b : y ^ p = 1) (e : π x = π y) : x = y := by
  have h : x*y⁻¹ ∈ center G := c.central (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have u : Commute x y := by
    have t := mem_center_iff.mp h y
    rw [inv_mul_cancel_right] at t
    exact (mul_inv_eq_iff_eq_mul.mp (by rwa [mul_assoc])).symm
  obtain ⟨m,⟨k,t⟩,z⟩ := c.scalar
  apply mul_inv_eq_one.mp
  calc
    _ = (x*y⁻¹)^m := (z _ h).symm
    _ = 1 := by rw [t,pow_mul,u.inv_right.mul_pow,a,inv_pow,b,inv_one,one_mul,one_pow]

theorem commutes (b : y ^ p = 1) (e : Commute (π x) (π y)) : Commute x y := by
  apply mul_inv_eq_iff_eq_mul.mp
  apply c.unique _ b
  · rw [map_mul,map_mul,map_inv,e.eq,mul_inv_cancel_right]
  exact ((map_pow (MulAut.conj x) y p).symm.trans
    ((congrArg (MulAut.conj x) b).trans (map_one _)))

end Cover
end QIso.Supplement.PolarModel
