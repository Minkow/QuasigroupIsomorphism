import Quasigroup.SectionExtension

/-! All possible additive errors of lifts above each group
element. Closure under composition suffices for the kernel and
the exact fibers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

structure Errors (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] where
  has : G → V → Prop
  one : has 1 0
  total : ∀ g, ∃ x, has g x
  mult : ∀ {g h x y}, has g x → has h y → has (g*h) (x+g • y)

namespace Errors
variable (E : Errors G V) {g : G} {x y : V}

theorem add (a : E.has 1 x) (b : E.has g y) : E.has g (x+y) := by
  simpa only [one_mul,one_smul] using E.mult a b

theorem times (a : E.has 1 x) (n : ℕ) : E.has 1 (n • x) := by
  induction n with
  | zero => rw [zero_smul]; exact E.one
  | succ n h => rw [succ_nsmul]; exact E.add h a

variable [Finite V]

def kernel : AddSubgroup V where
  carrier := {x | E.has 1 x}
  zero_mem' := E.one
  add_mem' := E.add
  neg_mem' := by
    intro x h
    have t : (addOrderOf x - 1) • x = -x := by
      apply eq_neg_of_add_eq_zero_left
      rw [←succ_nsmul,Nat.sub_add_cancel (addOrderOf_pos x),addOrderOf_nsmul_eq_zero]
    rw [←t]
    exact E.times h _

theorem difference (a : E.has g x) (b : E.has g y) : x-y ∈ E.kernel := by
  obtain ⟨z,h⟩ := E.total g⁻¹
  have u : x+g • z ∈ E.kernel := by
    change E.has 1 _
    simpa only [mul_inv_cancel] using E.mult a h
  have v : y+g • z ∈ E.kernel := by
    change E.has 1 _
    simpa only [mul_inv_cancel] using E.mult b h
  simpa only [add_sub_add_right_eq_sub] using E.kernel.sub_mem u v

theorem stable : InvariantUnder G E.kernel := by
  intro g x hx
  obtain ⟨y,hy⟩ := E.total g
  have h : E.has g (y+g • x) := by
    simpa only [mul_one] using E.mult hy (show E.has 1 x from hx)
  simpa only [add_sub_cancel_left] using E.difference h hy

abbrev π := QuotientAddGroup.mk' E.kernel

theorem fiber (a : E.has g x) : E.has g y ↔ E.π y = E.π x := by
  constructor
  · exact fun b => QuotientAddGroup.eq_iff_sub_mem.mpr (E.difference b a)
  intro h
  have t : y-x ∈ E.kernel := QuotientAddGroup.eq_iff_sub_mem.mp h
  simpa only [sub_add_cancel] using E.add t a

abbrev act := ((Section.neutral G V).bySpace E.stable).act

def patch : letI := E.act; Patch G (V ⧸ E.kernel) := by
  letI := E.act
  refine ⟨fun g z => ∃ x, E.has g x ∧ E.π x = z,?_,?_⟩
  · intro g
    obtain ⟨x,h⟩ := E.total g
    refine ⟨E.π x,⟨x,h,rfl⟩,?_⟩
    rintro _ ⟨y,k,rfl⟩
    exact (E.fiber h).mp k
  rintro g h _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
  exact ⟨_,E.mult a b,by
    rw [map_add]
    exact congrArg (E.π x + ·) (((Section.neutral G V).bySpace E.stable).project g y).symm⟩

variable [Module (ZMod p) V]

theorem simultaneous (good : AllSections.{u,v,v} p G V) :
    ∃ z, ∀ g, E.has g (g • z-z) := by
  letI := E.act
  letI : Module (ZMod p) (V ⧸ E.kernel) := AddCommGroup.zmodModule (by
    intro w
    obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective E.kernel w
    rw [←map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero])
  obtain ⟨w,hw⟩ := good (Section.quotient E.stable (Section.neutral G V)) E.patch
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective E.kernel w
  refine ⟨z,fun g => ?_⟩
  obtain ⟨x,a,b⟩ := E.patch.fixes g
  apply (E.fiber a).mpr
  have e : g • E.π z = E.π (g • z) := ((Section.neutral G V).bySpace E.stable).project g z
  change E.π (g • z - z) = E.π x
  rw [b,hw,map_sub,←e]

end Errors
end QIso.FlagLift
