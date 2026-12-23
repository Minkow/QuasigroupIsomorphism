import Quasigroup.KernelRounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-! Both arguments may use just the surviving basis. For a fixed x
and any y, the same characteristic polynomial is obtained at xz with
z = y(xy)^(p-1). This z belongs to the current ideal. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial Multiplicity
universe u w
variable {R : Type u} [Ring R] {ν : Type w} [Fintype ν] [DecidableEq ν]
    {p : ℕ} [Fact p.Prime] (ρ : R →+* Matrix ν ν (ZMod p)) [Module (ZMod p) R]

theorem localize (i : ℕ) (x : survivors ρ i) (y : R) :
    ∃ z : survivors ρ i, (ρ (x.val*z.val)).charpolyRev = (ρ (x.val*y)).charpolyRev := by
  have e : p-1 = 1+(p-2) := by
    have h := (Fact.out : p.Prime).two_le
    omega
  have pos := (Fact.out : p.Prime).pos
  let z := y * (x.val*y)^(p-1)
  have hz : z ∈ survivors ρ i := by
    rw [mem]
    unfold z
    rw [e,pow_add,pow_one]
    exact left ρ (right ρ (right ρ ((mem ρ i _).mp x.property) y) _) y
  refine ⟨⟨z,hz⟩,?_⟩
  change (ρ (x.val*(y*(x.val*y)^(p-1)))).charpolyRev = _
  rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel pos,map_pow,← Matrix.reverse_charpoly,
    ← Matrix.reverse_charpoly,ZMod.charpoly_pow_card]

def pairing (i : ℕ) : survivors ρ i →ₗ[ZMod p] survivors ρ i →ₗ[ZMod p] ZMod p :=
  (LinearMap.lcomp (ZMod p) (ZMod p) (survivors ρ i).subtype).comp (form ρ i)

theorem restrict_ker (i : ℕ) : LinearMap.ker (pairing ρ i) = LinearMap.ker (form ρ i) := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    ext y
    obtain ⟨z,t⟩ := localize ρ i x y
    have eq : (ρ (x.val*z.val)).charpolyRev.coeff (p^i) = 0 :=
      LinearMap.congr_fun h z
    rw [t] at eq
    exact eq
  intro h
  ext z
  exact LinearMap.congr_fun h z.val

theorem within (i : ℕ) (x : survivors ρ i) (Y : Set (survivors ρ i))
    (spans : Submodule.span (ZMod p) Y = ⊤) :
    x.val ∈ survivors ρ (i+1) ↔ ∀ z ∈ Y, test ρ (p^i) x.val z.val = 0 := by
  rw [← kernel,← restrict_ker,LinearMap.mem_ker]
  exact ⟨fun h y _ => LinearMap.congr_fun h y,fun t => LinearMap.ext_on spans (fun {z} => t z)⟩

end QIso.DirectRadical
