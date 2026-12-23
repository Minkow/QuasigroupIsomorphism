import Quasigroup.NilFromTrace
import Quasigroup.NilIdeal

/-! A nonzero matrix entry gives a nonzero idempotent by multiplication
on the two sides. Thus a nil kernel of a full product of matrix algebras
is the greatest nil ideal, and is stable under every involution. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w t
variable {p : ℕ} [Fact p.Prime]
    {R : Type u} [Ring R] {ν : Type v} [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : ι → Type t} [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    {m : ι → ℕ} {n : ℕ}

open Congruence.Filtration

section
variable {F : Type*} [Field F] {δ : Type*} [DecidableEq δ] [Fintype δ]

theorem detects (A : Matrix δ δ F) (nil : ∀ U V, IsNilpotent (U*A*V)) : A = 0 := by
  apply Matrix.ext
  intro i j
  change A i j = 0
  by_contra ne
  have h := nil (Matrix.single i i (A i j)⁻¹) (Matrix.single j i 1)
  rw [Matrix.single_mul_mul_single,inv_mul_cancel₀ ne,mul_one] at h
  let e : Matrix δ δ F := Matrix.single i i 1
  have t : IsIdempotentElem e := by
    change e * e = e
    rw [show e = Matrix.single i i (1:F) from rfl,Matrix.single_mul_single_same,one_mul]
  obtain ⟨k,hk⟩ := h
  have zero : e = 0 := by
    rw [← t.pow_succ_eq k,pow_succ]
    exact (congrArg (· * e) hk).trans (zero_mul e)
  have z := congrArg (fun M : Matrix δ δ F => M i i) zero
  simp [e] at z

end

namespace Diagram
variable (D : Diagram p R ν K m n)

theorem identify (x : R) (h : ∀ a b, IsNilpotent (a*x*b)) : x ∈ D.radical := by
  apply (D.mem _).mpr
  apply _root_.funext
  intro j
  apply detects
  intro U V
  obtain ⟨a,ha⟩ := D.onto (Function.update (0 : Blocks K m) j U)
  obtain ⟨b,hb⟩ := D.onto (Function.update (0 : Blocks K m) j V)
  obtain ⟨l,hl⟩ := h a b
  have t := congrArg D.π hl
  rw [map_pow,map_mul,map_mul,ha,hb,map_zero] at t
  have e := congrFun t j
  rw [Pi.pow_apply,Pi.mul_apply,Pi.mul_apply,Function.update_self,Function.update_self] at e
  exact ⟨l,e⟩

theorem maximal (I : TwoSidedIdeal R) (nil : ∀ y ∈ I, IsNilpotent y) : I ≤ D.radical :=
  fun x hx => D.identify x (fun _ _ => nil _ (I.mul_mem_right _ _ (I.mul_mem_left _ _ hx)))

variable (faithful : Function.Injective D.act)
include faithful

theorem intrinsic (x : R) : x ∈ D.radical ↔ ∀ a b, IsNilpotent (a*x*b) :=
  ⟨fun h _ _ => D.nilpotent faithful (D.radical.mul_mem_right _ _
    (D.radical.mul_mem_left _ _ h)),D.identify x⟩

theorem invariant [StarRing R] : Stable D.radical := by
  intro x hx
  apply D.identify
  intro a b
  obtain ⟨i,t⟩ := (D.intrinsic faithful x).mp hx (star b) (star a)
  have z := congrArg star t
  rw [star_pow,star_mul,star_mul,star_star,star_star,star_zero,← mul_assoc] at z
  exact ⟨i,z⟩

theorem limit [Finite R] :
    ∃ i, power D.radical i = ⊥ ∧ i ≤ Nat.log2 (Nat.card R) :=
  from_nil D.radical (fun _ h => D.nilpotent faithful h)

end Diagram
end QIso.Multiplicity
