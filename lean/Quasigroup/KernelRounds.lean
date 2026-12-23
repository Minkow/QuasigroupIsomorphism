import Quasigroup.PrimeSteps
import Quasigroup.ProbeList
import Mathlib.Algebra.Module.ZMod

/-! The current subspace and the actual bilinear map at a power of p.
A fixed spanning set for the whole algebra suffices on the right. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial Multiplicity
universe u w
variable {R : Type u} [Ring R] {ν : Type w} [Fintype ν] [DecidableEq ν]
    {p : ℕ} [Fact p.Prime] (ρ : R →+* Matrix ν ν (ZMod p)) [Module (ZMod p) R]

def survivors (i : ℕ) : Submodule (ZMod p) R :=
  (AddSubgroup.toZModSubmodule p)
    { carrier := {x | level ρ (p^i) x}
      zero_mem' := vanish ρ _
      add_mem' := fun ha hb => plus ρ ha (pow_pos (Fact.out : p.Prime).pos _) hb
      neg_mem' := fun ha => neg ρ ha }

theorem mem (i : ℕ) (x : R) : x ∈ survivors ρ i ↔ level ρ (p^i) x := Iff.rfl

def form (i : ℕ) : survivors ρ i →ₗ[ZMod p] R →ₗ[ZMod p] ZMod p :=
  let d := p^i
  have pos : 0 < d := pow_pos (Fact.out : p.Prime).pos _
  let f : survivors ρ i → R →ₗ[ZMod p] ZMod p := fun x =>
    AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' (test ρ d x.val) (row ρ pos x.property))
  AddMonoidHom.toZModLinearMap p (AddMonoidHom.mk' f (by
    intro x z
    ext y
    exact column ρ pos x.property y z.val))

theorem kernel (i : ℕ) (x : survivors ρ i) :
    x ∈ LinearMap.ker (form ρ i) ↔ x.val ∈ survivors ρ (i+1) := by
  rw [LinearMap.mem_ker,mem,batch ρ p i,and_iff_right ((mem ρ i _).mp x.property)]
  exact LinearMap.ext_iff

theorem checked (Y : Set R) (spans : Submodule.span (ZMod p) Y = ⊤) (i : ℕ) (x : R) :
    x ∈ scan p ρ Y i ↔ x ∈ survivors ρ i := by
  induction i with
  | zero =>
    rw [scan,mem,pow_zero]
    exact iff_of_true (Set.mem_univ _) (start _ _)
  | succ i ih =>
    rw [scan,Set.mem_setOf_eq,ih]
    constructor
    · rintro ⟨hx,t⟩
      let a : survivors ρ i := ⟨x,hx⟩
      apply (kernel ρ i a).mp
      rw [LinearMap.mem_ker]
      exact LinearMap.ext_on spans (fun {z} hz => t z hz)
    intro hx
    obtain ⟨old,t⟩ := (batch ρ p i x).mp hx
    exact ⟨old,fun y _ => t y⟩

end QIso.DirectRadical
