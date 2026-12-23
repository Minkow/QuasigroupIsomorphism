import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Index

/-! Pair opposite rectangles using the ordinary linear trace
followed by any nonzero additive character of the scalar field.
Normalization by the field degree is unnecessary. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable {p : ℕ} [Fact p.Prime] [FiniteDimensional K A] [FiniteDimensional K D]

def prime (p : ℕ) (K A : Type*) [Field K] [CharP K p] [AddCommGroup A] [Module K A] :
    Module (ZMod p) A :=
  AddCommGroup.zmodModule (fun x => by
    rw [←Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul])

omit [FiniteDimensional K A] in
theorem prescribed (a : A) (h : a ≠ 0) (t : K) : ∃ f : A →ₗ[K] K, f a = t := by
  obtain ⟨f,hf,_⟩ := (⊥ : Submodule K A).exists_dual_map_eq_bot_of_notMem
    (show a ∉ (⊥ : Submodule K A) from h) inferInstance
  exact ⟨(t / f a) • f,by rw [smul_apply,smul_eq_mul,div_mul_cancel₀ _ hf]⟩

theorem coordinate (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [CharP K p] :
    ∃ ψ : K →+ ZMod p, ψ 1 = 1 := by
  letI := prime p K K
  obtain ⟨f,h⟩ := prescribed (1 : K) one_ne_zero (1 : ZMod p)
  exact ⟨f.toAddMonoidHom,h⟩

def pairing (ψ : K →+ ZMod p) (y : A →ₗ[K] D) : (D →ₗ[K] A) →+ ZMod p :=
  AddMonoidHom.mk' (fun x => ψ (trace K D (y.comp x))) (by
    intro a b
    dsimp only
    rw [comp_add,map_add,map_add])

variable {ψ : K →+ ZMod p}

theorem symmetric (y : A →ₗ[K] D) (x : D →ₗ[K] A) :
    pairing ψ y x = pairing ψ x y := congrArg ψ (trace_comp_comm' x y)

omit [FiniteDimensional K A] in
theorem detects (one : ψ 1 = 1) (y : A →ₗ[K] D) (zero : ∀ x, pairing ψ y x = 0) : y = 0 := by
  ext a
  change y a = 0
  by_contra ne
  obtain ⟨φ,e⟩ := prescribed _ ne (1 : K)
  have t := zero (φ.smulRight a)
  change ψ (trace K D (y.comp (φ.smulRight a))) = 0 at t
  have eq : y.comp (φ.smulRight a) = φ.smulRight (y a) := by ext; simp
  rw [eq,trace_smulRight,e,one] at t
  exact one_ne_zero t

theorem faithful (one : ψ 1 = 1) : Function.Injective (pairing (A := A) (D := D) ψ) := by
  intro y z h
  refine sub_eq_zero.mp (detects one _ ?_)
  intro x
  rw [symmetric,map_sub,symmetric,symmetric x z,h,sub_self]

end QIso.SmallIndex
