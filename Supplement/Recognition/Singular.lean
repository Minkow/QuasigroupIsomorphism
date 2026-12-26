import Supplement.Recognition.Fixed
import Supplement.Normalizer.TwoPlanes

/-!
# Singular subspaces for a form with an optional quadratic marking
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {T : Subgroup (V ≃ₗ[K] V)} {A : Subgroup T} (O : Model K V)

def Singular (x : V) := O.B x x = 0 ∧ O.q x = 0

def Totally (U : Submodule K V) :=
  (∀ x ∈ U, ∀ y ∈ U, O.B x y = 0) ∧ ∀ x ∈ U, O.q x = 0

theorem q_scale (c : K) (x : V) : O.q (c • x) = c*c*O.q x := by
  cases t : O.marked with
  | false => simp [(O.plain t).1]
  | true => exact (O.extra t).2.1 c x

theorem q_origin : O.q 0 = 0 := by
  simpa only [zero_smul,zero_mul] using q_scale O 0 0

theorem q_orth {x y : V} (a : O.B x y = 0) : O.q (x+y) = O.q x + O.q y := by
  cases t : O.marked with
  | false => simp [(O.plain t).1]
  | true => rw [(O.extra t).2.2,a,add_zero]

theorem origin : Singular O 0 := ⟨O.B.zero_left _,q_origin O⟩

variable {O} {x y : V} {U L : Submodule K V}

theorem Singular.scale (s : Singular O x) (c : K) : Singular O (c • x) := by
  constructor
  · rw [O.B.scale,O.B.scale_left,s.1,mul_zero,mul_zero]
  rw [q_scale,s.2,mul_zero]

theorem Singular.add (s : Singular O x) (t : Singular O y) (h : O.B x y = 0) :
    Singular O (x+y) := by
  constructor
  · rw [O.B.add_left,O.B.add,O.B.add,s.1,t.1,h,O.B.flip_zero h,add_zero,add_zero]
  rw [q_orth O h,s.2,t.2,add_zero]

theorem Singular.image (s : Singular O x) {g : V ≃ₗ[K] V} (h : g ∈ fullGroup O) :
    Singular O (g x) := ⟨(h.1 _ _).trans s.1,(h.2 _).trans s.2⟩

theorem Totally.singular (h : Totally O U) (m : x ∈ U) : Singular O x :=
  ⟨h.1 x m x m,h.2 x m⟩

theorem Totally.small [Finite K] [Finite V] (h : Totally O U) :
    2 * finrank K U ≤ finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have e : U ≤ perp O.B U := fun x m => h.1 x m
  have := finrank_mono e
  have := codimension O.B U
  omega

theorem Preserves.perpendicular (s : T ≤ fullGroup O) (u : Preserves A U) :
    Preserves A (perp O.B U) := by
  intro g m x hx y hy
  have b : g.val.symm y ∈ U := u g⁻¹ (A.inv_mem m) y hy
  have t := (s g.property).1 x (g.val.symm y)
  rw [g.val.apply_symm_apply] at t
  exact t.trans (hx _ b)

variable (O L)

def singularPart : Submodule K V where
  carrier := {x | x ∈ L ∧ x ∈ perp O.B L ∧ O.q x = 0}
  zero_mem' := ⟨L.zero_mem,(perp O.B L).zero_mem,q_origin O⟩
  add_mem' {x y} a b := ⟨L.add_mem a.1 b.1,(perp O.B L).add_mem a.2.1 b.2.1,
    by rw [q_orth O (a.2.1 _ b.1),a.2.2,b.2.2,add_zero]⟩
  smul_mem' c x a := ⟨L.smul_mem c a.1,(perp O.B L).smul_mem c a.2.1,
    by rw [q_scale,a.2.2,mul_zero]⟩

theorem singularPart_totally : Totally O (singularPart O L) :=
  ⟨fun _ h _ k => h.2.1 _ k.1,fun _ h => h.2.2⟩

theorem singularPart_preserved (s : T ≤ fullGroup O) (h : Preserves A L) :
    Preserves A (singularPart O L) := by
  intro g m x hx
  exact ⟨h g m x hx.1,h.perpendicular s g m x hx.2.1,((s g.property).2 x).trans hx.2.2⟩

end QIso.Supplement.Recognition
