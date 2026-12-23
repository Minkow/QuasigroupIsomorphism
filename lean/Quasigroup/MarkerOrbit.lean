import Quasigroup.FixedFreeRotation

/-! A three-term relation on generators excludes every invariant
additive character, even when the center has nontrivial fixed points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Subgroup
universe u v w i j
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {s r g : G} {P H : Subgroup G}

def OrbitLaw (s u : G) := u*(s*s)*u = s*u*s

def seeds (s : G) (P : Subgroup G) : Set G := {u | u ∈ P ∧ OrbitLaw s u}
def orbitPart (s : G) (P : Subgroup G) := closure (seeds s P)

theorem orbitPart_le (s : G) (P : Subgroup G) : orbitPart s P ≤ P :=
  (closure_le P).mpr (fun _ h => h.1)

theorem orbitPart_mem (h : g ∈ P) (b : OrbitLaw s g) : g ∈ orbitPart s P :=
  subset_closure (show g ∈ seeds s P from ⟨h,b⟩)

theorem OrbitLaw.move (b : OrbitLaw s g) (a : s*r = r*s) : OrbitLaw s (r*g*r⁻¹) := by
  let φ := (MulAut.conj r).toMonoidHom
  have e : φ s = s := by
    change r*s*r⁻¹ = s
    rw [←a,mul_inv_cancel_right]
  have k := congrArg φ b
  simp only [map_mul,e] at k
  exact k

theorem normal_orbitPart (a : s*r = r*s)
    (h : ∀ u ∈ P, r*u*r⁻¹ ∈ P) : ∀ u ∈ orbitPart s P, r*u*r⁻¹ ∈ orbitPart s P := by
  let φ := (MulAut.conj r).toMonoidHom
  have inc : orbitPart s P ≤ (orbitPart s P).comap φ := by
    apply (closure_le _).mpr
    intro u m
    exact orbitPart_mem (h u m.1) (m.2.move a)
  exact fun _ m => inc m

theorem OrbitLaw.identity (h : OrbitLaw s g) :
    g * (s*(s*g*s⁻¹)*s⁻¹) = s*g*s⁻¹ := by
  calc
    _ = (g*(s*s)*g)*s⁻¹*s⁻¹ := by simp only [mul_assoc]
    _ = _ := by rw [h,mul_inv_cancel_right]

theorem vanishes {A : Type v} [Group A] (τ : A →* A)
    (f : A → ZMod p) (law : Homogeneous f) (inv : ∀ a, f (τ a) = f a)
    {x : A} (b : x * τ (τ x) = τ x) : f x = 0 := by
  have t := congrArg f b
  rw [law,inv,inv] at t
  exact add_left_cancel (t.trans (add_zero _).symm)

theorem homogeneous_closure {A : Type v} [Group A] {S : Set A} (f : A → ZMod p)
    (law : Homogeneous f) (h : ∀ x ∈ S, f x = 0) :
    ∀ x ∈ closure S, f x = 0 := by
  have z : f 1 = 0 := by
    have e := law 1 1
    rw [one_mul] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  intro x a
  induction a using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => exact z
  | mul _ _ _ _ u v => rw [law,u,v,zero_add]
  | inv x _ u =>
    have e := law x x⁻¹
    rwa [mul_inv_cancel,z,u,zero_add,eq_comm] at e


end QIso.Moving
