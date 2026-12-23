import Quasigroup.PrimeCutsAtlas

/-! Build the simultaneous cover input. Only the global group bound pays for the cover estimates. The index continues to use the smaller volume bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

variable [Finite G] {D} (m : volume D ≤ 2^a) (e : Function.Injective (fun i => (D i).p))
    (base : IsSolvable (start D)) (size : Nat.card G ≤ 2^q) (v : a ≤ q)
include m e base size v

omit [Finite G] in
theorem assembly (Z : Choices D B q b) :
    Assembly (J := row D B) (C := component D B) (L := fun k => (Z k).L)
      (board D B) (fun i => (D i).p) (primes D) q b (splitMap D B Z) where
  start := base
  pieces i := (B i).cut.small
  separate i j ne := (Nat.coprime_primes (Fact.out : (D i).p.Prime)
    (Fact.out : (D j).p.Prime)).mpr (fun h => ne (e h))
  degree i := (D i).see (B i)
    (((one D i).trans m).trans (Nat.pow_le_pow_right (by decide) v))
  two := Finset.mem_insert_self _ _
  primes i := ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,rfl⟩),Fact.out⟩
  mass := size
  covers k := (Z k).onto
  tiny k := (Z k).tiny
  factors k := (Z k).factors

theorem endpoint (law : Multipliers.{u}) (r : 43 ≤ l)
    (w : q^8 < 2^((l-14)/2)) (ratio : q*10 ≤ ((l-10)/8)^2*b) :
    Endpoint (map D B) q
      (Cover.Local.lengthCap (Fintype.card (rows D B) * Corners.classCap b)) (primes D) := by
  obtain ⟨Z⟩ := covers D B law r w ratio
  exact (assembly B m e base size v Z).final

end QIso.PrimeCuts

