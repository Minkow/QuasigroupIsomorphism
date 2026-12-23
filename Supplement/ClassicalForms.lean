import Quasigroup.WittSymmetry
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Full isometry groups of the forms in the search

A quadratic marking is part of the data. Its isometries are determined
by the quadratic form even when the polar form is alternating.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Sesqui Polar Subgroup Module
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

def quadraticGroup (K : Type v) [Field K] [Module K V] (q : V → K) :
    Subgroup (V ≃ₗ[K] V) where
  carrier := {g | ∀ x, q (g x) = q x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g.symm x)).symm

def fullGroup (O : Model K V) := O.B.iso ⊓ quadraticGroup K O.q

/-- A nonsingular quadratic space is presented with its polar form. -/
structure QuadraticData (B : Form K V) (q : V → K) : Prop where
  bilinear : ∀ c, B.σ c = c
  homogeneous : ∀ (a : K) x, q (a • x) = a*a*q x
  polar : ∀ x y, q (x+y) = q x + q y + B x y

theorem quadratic_subgroup {B : Form K V} {q : V → K} (h : QuadraticData B q) :
    quadraticGroup K q ≤ B.iso := by
  intro f hf x y
  have t := h.polar (f x) (f y)
  change ∀ x, q (f x) = q x at hf
  rw [←map_add,hf,hf,hf,h.polar] at t
  exact (add_left_cancel t).symm

/-- The full group is used here. We take its derived group separately. -/
inductive Classical (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :
    Subgroup (V ≃ₗ[K] V) → Prop
  | linear : Classical K V ⊤
  | symplectic (B : Form K V) (id : ∀ c, B.σ c = c) (alt : B.Alternating) :
      Classical K V B.iso
  | unitary (B : Form K V) (nonid : ∃ c, B.σ c ≠ c) (inv : ∀ c, B.σ (B.σ c) = c)
      (hermitian : B.ε = 1) : Classical K V B.iso
  | orthogonal (B : Form K V) (q : V → K) (data : QuadraticData B q) :
      Classical K V (quadraticGroup K q)

namespace Forms

variable (O : Model K V)

/-- Elementary degree-two Hilbert 90, also valid in characteristic two. -/
theorem normalize (h : ∃ c, O.s.σ c ≠ c) :
    ∃ b : K, b ≠ 0 ∧ O.s.σ b = b * (-O.s.η) := by
  obtain ⟨a,ha⟩ : ∃ a : K, O.s.σ a - O.s.σ O.s.η * a ≠ 0 := by
    by_contra! eq
    have u : O.s.σ O.s.η = 1 := by
      have w := sub_eq_zero.mp (eq 1)
      rw [map_one,mul_one] at w
      exact w.symm
    obtain ⟨a,ha⟩ := h
    exact ha (by simpa [u] using sub_eq_zero.mp (eq a))
  refine ⟨_, ha, ?_⟩
  rw [map_sub,map_mul,O.s.invol,O.s.invol]
  have aux := O.s.norm
  linear_combination -a * aux

def hermitian (b : K) (nz : b ≠ 0) (eq : O.s.σ b = b * (-O.s.η)) :
    Form K V where
  σ := O.s.σ
  ε := 1
  val x y := b * O.B x y
  add x y z := by rw [O.B.add,mul_add]
  scale a x y := by rw [O.B.scale,mul_left_comm]
  swap x y := by
    rw [O.B.swap,O.sign,O.twist,map_mul,eq,one_mul,mul_assoc]
  reg x h := O.B.reg x fun y => (mul_eq_zero.mp (h y)).resolve_left nz

theorem same_hermitian (b : K) (nz : b ≠ 0) (eq : O.s.σ b = b * (-O.s.η)) :
    (hermitian O b nz eq).iso = O.B.iso := by
  ext f
  change (∀ x y, b * O.B (f x) (f y) = b * O.B x y) ↔ _
  exact ⟨fun h x y => mul_left_cancel₀ nz (h x y),
    fun h x y => congrArg (b * ·) (h x y)⟩

theorem plain_group (un : O.marked = false) : fullGroup O = O.B.iso := by
  apply inf_eq_left.mpr
  intro f _ x
  rw [(O.plain un).1]
  rfl

theorem marked_group (mk : O.marked = true) :
    QuadraticData O.B O.q ∧ fullGroup O = quadraticGroup K O.q := by
  obtain ⟨sk,h,q⟩ := O.extra mk
  have d : QuadraticData O.B O.q := ⟨fun c => by rw [O.twist,sk.identity],h,q⟩
  exact ⟨d, inf_eq_right.mpr (quadratic_subgroup d)⟩

/-- If the diagonal is nonzero, the adjustment in the unmarked model
forces two to be invertible. This excludes the unmarked nonalternating
symmetric case in characteristic two. -/
theorem nonalternating (un : O.marked = false) (id : ∀ c, O.s.σ c = c)
    (ne : ¬ O.B.Alternating) :
    (2 : K) ≠ 0 ∧ ∀ x y, O.B y x = O.B x y := by
  obtain ⟨x,hx⟩ := not_forall.mp ne
  have e : O.B.ε = 1 := by
    have w := O.B.swap x x
    rw [O.twist,id] at w
    exact mul_right_cancel₀ hx (w.symm.trans (one_mul _).symm)
  have sym (x y : V) : O.B y x = O.B x y := by
    rw [O.B.swap,O.twist,id,e,one_mul]
  refine ⟨fun h => ?_,sym⟩
  obtain ⟨t,ht⟩ := (O.plain un).2 x
  have eta : O.s.η = -1 := by rw [O.sign] at e; exact neg_eq_iff_eq_neg.mp e
  change O.B x x + t - O.s.η * O.s.σ t = 0 at ht
  rw [id,eta,neg_one_mul,sub_neg_eq_add,add_assoc,←two_mul,h,zero_mul,add_zero] at ht
  exact hx ht

theorem odd_quadratic (id : ∀ c, O.s.σ c = c)
    (two : (2 : K) ≠ 0) (sym : ∀ x y, O.B y x = O.B x y) :
    ∃ q, QuadraticData O.B q ∧ O.B.iso = quadraticGroup K q := by
  let q (x : V) := O.B x x / 2
  have data : QuadraticData O.B q := by
    refine ⟨fun c => by rw [O.twist,id], ?_, ?_⟩
    · intro a x
      simp only [q,O.B.scale_left,O.B.scale,O.twist,id]
      ring
    intro x y
    simp only [q,O.B.add_left,O.B.add]
    rw [sym x y]
    field_simp
    ring
  refine ⟨q,data,le_antisymm ?_ (quadratic_subgroup data)⟩
  intro f h x
  exact congrArg (· / (2 : K)) (h x x)

theorem classify : Classical K V (fullGroup O) := by
  cases flag : O.marked with
  | true =>
    obtain ⟨data,e⟩ := marked_group O flag
    rw [e]
    exact .orthogonal _ _ data
  | false =>
    rw [plain_group O flag]
    by_cases id : ∀ c, O.s.σ c = c
    · by_cases alt : O.B.Alternating
      · exact .symplectic O.B (fun c => by rw [O.twist,id]) alt
      obtain ⟨two,sym⟩ := nonalternating O flag id alt
      obtain ⟨q,data,e⟩ := odd_quadratic O id two sym
      rw [e]
      exact .orthogonal _ q data
    have twisted := not_forall.mp id
    obtain ⟨b,nz,h⟩ := normalize O twisted
    rw [← same_hermitian O b nz h]
    exact .unitary (hermitian O b nz h) twisted O.s.invol rfl

end Forms
end QIso.Supplement
