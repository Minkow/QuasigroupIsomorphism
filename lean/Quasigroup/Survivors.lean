import Quasigroup.RootPullback
import Quasigroup.Residual

/-! The projected stabilizer after the short graph tests and its
entire preimage. The preimage is saturated over the projected group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

open Module
namespace Laws
variable (U : Laws N L) (S : Slots N p) [DecidableEq I] [DecidableEq J] (a : ℕ)

abbrev Clear (L : Rows (ZMod p) E strip) (a : ℕ) := clean L.boundary a
abbrev Image (L : Rows (ZMod p) E strip) := LinearMap.range L.boundary
abbrev Rest (L : Rows (ZMod p) E strip) (a : ℕ) := residual L.boundary a

omit [DecidableEq I] [DecidableEq J] in
theorem trivial_error : U.err 1 = 0 := by
  letI := U.act
  exact (U.patch_err 1).symm.trans U.patch.identity

omit [DecidableEq I] [DecidableEq J] in
theorem inverse (g : G) : U.err g⁻¹ = -(U.onD g⁻¹ (U.err g)) := by
  have e := U.law g⁻¹ g
  rw [inv_mul_cancel,U.trivial_error] at e
  exact eq_neg_of_add_eq_zero_left e.symm

def survive : Subgroup G where
  carrier := {g | U.err g ∈ Clear L a}
  one_mem' := by rw [Set.mem_setOf_eq,U.trivial_error]; exact (Clear L a).zero_mem
  mul_mem' := fun {g h} hg hh => by
    change U.err (g*h) ∈ Clear L a
    rw [U.law]
    exact (Clear L a).add_mem hg ((U.motion S g).annihilator hh)
  inv_mem' := fun {g} hg => by
    change U.err g⁻¹ ∈ Clear L a
    rw [U.inverse]
    exact (Clear L a).neg_mem ((U.motion S _).annihilator hg)

def answer := (U.survive S a).map π

theorem has_kernel : π.ker ≤ U.survive S a := by
  intro g hg
  obtain ⟨z,rfl⟩ := (N.range g).mp (MonoidHom.mem_ker.mp hg)
  change U.err (N.shift z) ∈ Clear L a
  rw [U.minus]
  exact contained ((Image L).neg_mem ⟨z,rfl⟩)

theorem member (g : G) :
    π g ∈ U.answer S a ↔ U.err g ∈ Clear L a := by
  constructor
  · rintro ⟨h,hh,e⟩
    have k : h⁻¹*g ∈ π.ker := MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,e,inv_mul_cancel])
    have q := (U.survive S a).mul_mem hh (U.has_kernel S a k)
    rw [mul_inv_cancel_left] at q
    exact q
  exact fun h => ⟨g,h,rfl⟩

def reset (h : G) (w : Space L.D) := U.onD h⁻¹ (w-U.err h)

omit [DecidableEq I] [DecidableEq J] in
theorem reset_eq (h g : G) (w : Space L.D) :
    U.err (h*g) - w = U.onD h (U.err g - U.reset h w) := by
  rw [U.law,reset,map_sub,← LinearMap.comp_apply (U.onD h) (U.onD h⁻¹),
    ← U.on_mul,mul_inv_cancel,U.on_id,LinearMap.id_apply]
  abel

omit [DecidableEq I] [DecidableEq J] in
theorem reset_class (h g : G) (w : Space L.D) :
    (Image L).mkQ (U.err (h*g)) = (Image L).mkQ w ↔
    (Image L).mkQ (U.err g) = (Image L).mkQ (U.reset h w) := by
  letI := U.act
  have t := (U.layer.target h g w).symm.trans (U.layer.solves (h*g) w)
  simp only [Patch.reset,U.patch_err] at t
  exact t.symm

include S in
theorem reset_clean (h : G) (w : Space L.D) (hw : U.err h - w ∈ Clear L a) :
    U.reset h w ∈ Clear L a :=
  (U.motion S h⁻¹).annihilator (by rw [← neg_sub]; exact (Clear L a).neg_mem hw)

theorem preimage (h : G) (w : Space L.D) (hw : U.err h - w ∈ Clear L a) (g : G) :
    U.err (h*g) - w ∈ Clear L a ↔ π g ∈ U.answer S a := by
  rw [U.member,U.reset_eq]
  have ok := U.reset_clean S a h w hw
  constructor
  · intro h'
    have x := (U.motion S h⁻¹).annihilator h'
    rw [← LinearMap.comp_apply,← U.on_mul,inv_mul_cancel,U.on_id,LinearMap.id_apply] at x
    exact ((Clear L a).sub_mem_iff_left ok).mp x
  intro m
  exact (U.motion S h).annihilator ((Clear L a).sub_mem m ok)

theorem detected_group [FiniteDimensional (ZMod p) (Space L.D)] (g : G) :
    U.compares S g 0 0 a ↔ π g ∈ U.answer S a := by
  rw [U.detected,U.member,map_zero,add_zero,sub_zero]

end Laws
end QIso.Glue.Active
