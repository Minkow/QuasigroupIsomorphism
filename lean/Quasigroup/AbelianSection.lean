import Quasigroup.NormalSection

/-! Construct the normalizing action from a commuting section,
a common multiple of its element orders and an action killing
the denominator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.NormalSection
universe u w t s
variable {G : Type u} [Group G] (H N : Subgroup G) [H.Normal] [N.Normal]

structure Abelian (H N : Subgroup G) (n : ℕ) : Prop where
  le : H ≤ N
  diff : ∀ x y : N, (x.val*y.val) / (y.val*x.val) ∈ H
  power : ∀ x : N, x.val^n ∈ H

namespace Abelian
variable {H N} {n : ℕ} (a : Abelian H N n)

def comm : CommGroup (Q H N) where
  __ := inferInstanceAs (Group (Q H N))
  mul_comm x y := by
    obtain ⟨s,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) x
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) y
    rw [←map_mul,←map_mul]
    exact QuotientGroup.eq_iff_div_mem.mpr (a.diff s t)

def module : letI := a.comm
    Module (ZMod n) (Additive (Q H N)) := by
  letI := a.comm
  apply AddCommGroup.zmodModule
  intro x
  obtain ⟨t,rfl⟩ := onto H N x
  change project H N t ^ n = 1
  rw [←map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (a.power t)

include a in
theorem trivial (t : N) : rho H N t.val = 1 := by
  letI := a.comm
  apply AddEquiv.ext
  intro x
  obtain ⟨s,rfl⟩ := onto H N x
  have e : (MulAut.conjNormal t.val) s = t * s * t⁻¹ := Subtype.ext rfl
  rw [equivariant,e]
  change Additive.ofMul (project H N (t*s*t⁻¹)) = Additive.ofMul (project H N s)
  apply congrArg Additive.ofMul
  rw [map_mul,map_mul,map_inv,mul_comm (project H N t),mul_inv_cancel_right]

variable {X : Type w} [MulAction G X] (k : Kills H X)

def normalize : letI := a.comm
    letI := translate H N k
    Normalizer G (Additive (Q H N)) X := by
  letI := a.comm
  letI := translate H N k
  refine ⟨rho H N,?_⟩
  intro g x y
  obtain ⟨t,rfl⟩ := onto H N x
  rw [action,equivariant,action,MulAut.conjNormal_apply,mul_smul,inv_smul_smul,mul_smul]

theorem represents : letI := a.comm
    letI := translate H N k
    (a.normalize k).Represents N := by
  letI := a.comm
  letI := translate H N k
  constructor
  · intro g m
    exact ⟨v H N ⟨g,m⟩,a.trivial ⟨g,m⟩,fun _ => rfl⟩
  intro x
  obtain ⟨t,rfl⟩ := onto H N x
  exact ⟨t.val,t.property,a.trivial t,fun _ => rfl⟩

end Abelian

end QIso.Shifts.NormalSection
