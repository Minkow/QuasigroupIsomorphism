import Supplement.QuadraticSmall

/-!
# The radical of an odd quadratic space in characteristic two

Nonsingularity here excludes nonzero singular vectors in the polar
radical. We derive that the radical is a line and that its vectors are
fixed individually. The alternating form on the quotient is constructed
using a linear section.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Submodule Sesqui
universe v

structure OddForm (K V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  two : (2 : K) = 0
  odd : ¬ Even (finrank K V)
  q : V → K
  B : V →ₗ[K] V →ₗ[K] K
  hom : ∀ (c : K) x, q (c • x) = c*c*q x
  polar : ∀ x y, q (x+y) = q x + q y + B x y
  regular : ∀ x, B x = 0 → q x = 0 → x = 0

namespace OddForm
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] (O : OddForm K V)

abbrev rad := LinearMap.ker O.B
abbrev space := V ⧸ O.rad
abbrev π : V →ₗ[K] O.space := O.rad.mkQ

theorem proj_zero (x : V) : O.π x = 0 ↔ O.B x = 0 := by
  rw [←LinearMap.mem_ker]
  change x ∈ LinearMap.ker O.rad.mkQ ↔ _
  rw [Submodule.ker_mkQ]
  rfl

theorem same (x y : V) : O.π x = O.π y ↔ O.B x = O.B y := by
  rw [←sub_eq_zero,←map_sub,O.proj_zero,map_sub,sub_eq_zero]

theorem swap (x y : V) : O.B x y = O.B y x := by
  have h := O.polar x y
  rw [add_comm x y,O.polar,add_comm (O.q y)] at h
  exact (add_left_cancel h).symm

theorem alt (x : V) : O.B x x = 0 := by
  have h := O.hom (1+1) x
  rw [add_smul,one_smul,O.polar] at h
  have e : (1:K)+1 = 0 := one_add_one_eq_two.trans O.two
  rw [e,zero_mul,zero_mul,←two_mul,O.two,zero_mul,zero_add] at h
  exact h

theorem q_zero : O.q 0 = 0 := by simpa using O.hom 0 0

theorem unique (x y : V) (proj : O.π x = O.π y) (e : O.q x = O.q y) : x = y := by
  have h : O.B (x-y) = 0 := by rw [map_sub,(O.same x y).mp proj,sub_self]
  have t := O.polar (x-y) y
  rw [sub_add_cancel,e,h,LinearMap.zero_apply,add_zero] at t
  exact sub_eq_zero.mp (O.regular _ h (add_right_cancel (t.symm.trans (zero_add _).symm)))

def pick : O.space →ₗ[K] V :=
  (O.π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr O.rad.mkQ_surjective)).choose

theorem picked (x : O.space) : O.π (O.pick x) = x :=
  LinearMap.congr_fun (O.π.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr O.rad.mkQ_surjective)).choose_spec x

theorem value (x y : V) : O.B (O.pick (O.π x)) (O.pick (O.π y)) = O.B x y := by
  rw [(O.same _ x).mp (O.picked _),O.swap,(O.same _ y).mp (O.picked _),O.swap]

def alternating : Form K O.space where
  σ := RingEquiv.refl K
  ε := 1
  val x y := O.B (O.pick x) (O.pick y)
  add x y z := by rw [map_add,map_add]
  scale a x y := by rw [map_smul,map_smul,smul_eq_mul]
  swap x y := by rw [one_mul]; exact O.swap _ _
  reg x h := by
    have m : O.B (O.pick x) = 0 := by
      apply LinearMap.ext
      intro y
      have u := h (O.π y)
      rw [O.swap,(O.same _ y).mp (O.picked _),O.swap] at u
      exact u
    exact (O.picked x).symm.trans ((O.proj_zero _).mpr m)

theorem alternating_proj (x y : V) : O.alternating (O.π x) (O.π y) = O.B x y :=
  O.value x y

theorem even [Finite V] : Even (finrank K O.space) := by
  letI : Finite O.space := Finite.of_surjective _ O.rad.mkQ_surjective
  exact alternating_even O.alternating (fun x => O.alt (O.pick x))

theorem normalized [Finite V] [Finite K] :
    ∃ z : V, O.π z = 0 ∧ O.q z = 1 := by
  have n : O.rad ≠ ⊥ := by
    intro zero
    letI : FiniteDimensional K V := Module.Finite.of_finite
    have e := O.rad.finrank_quotient_add_finrank
    have u : finrank K O.rad = 0 := by rw [zero,finrank_bot]
    rw [u,add_zero] at e
    exact O.odd (e ▸ O.even)
  obtain ⟨x,h,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have b : O.B x = 0 := h
  have nz : O.q x ≠ 0 := fun t => nx (O.regular _ b t)
  obtain ⟨a,r⟩ := Quadratic.square_root O.two (O.q x)⁻¹
  exact ⟨a • x,by rw [map_smul,(O.proj_zero _).mpr b,smul_zero],
    by rw [O.hom,r,inv_mul_cancel₀ nz]⟩

theorem radical_line [Finite K] {z : V} (hz : O.π z = 0) (norm : O.q z = 1) :
    O.rad = K ∙ z := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ((O.proj_zero z).mp hz)))
  intro x hx
  obtain ⟨a,r⟩ := Quadratic.square_root O.two (O.q x)
  apply mem_span_singleton.mpr
  exact ⟨a,O.unique _ _ (by rw [map_smul,hz,smul_zero,(O.proj_zero x).mpr hx])
    (by rw [O.hom,r,norm,mul_one])⟩

theorem preserves (g : quadraticGroup K O.q) (x y : V) : O.B (g.val x) (g.val y) = O.B x y := by
  have t := O.polar (g.val x) (g.val y)
  have e : ∀ x, O.q (g.val x) = O.q x := g.property
  rw [←map_add,e,e,e,O.polar] at t
  exact (add_left_cancel t).symm

theorem fixes (g : quadraticGroup K O.q) (x : V) (h : O.π x = 0) : g.val x = x := by
  apply O.unique _ _ _ (g.property x)
  rw [h,O.proj_zero]
  apply LinearMap.ext
  intro y
  obtain ⟨y,rfl⟩ := g.val.surjective y
  rw [O.preserves,(O.proj_zero _).mp h,LinearMap.zero_apply,LinearMap.zero_apply]

end OddForm
end QIso.Supplement
