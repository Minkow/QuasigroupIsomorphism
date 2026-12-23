import Quasigroup.HyperbolicReserve

/-! The elementary group is exactly the commutator subgroup of all isometries. Matching two complementary blocks replaces the use of class-specific invariants. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

theorem derived_le (s : Shape K) (r : 18 ≤ Fintype.card I) :
    ⁅full s I,full s I⁆ ≤ elementaryGroup s I := by
  apply Subgroup.commutator_le.mpr
  intro g a h b
  change Safe s g at a
  change Safe s h at b
  obtain ⟨u,x,v,y,c⟩ := opposite_blocks a b r
  let E := elementaryGroup s I
  let t := u*(g*v*g⁻¹)
  let z := v*(h*u*h⁻¹)
  have d : t ∈ E := E.mul_mem x (a.normalize y)
  have f : z ∈ E := E.mul_mem y (b.normalize x)
  have eq : t * ⁅g,h⁆ = z := by
    rw [commutatorElement_def]
    calc
      _ = (u*g*(v*h))*g⁻¹*h⁻¹ := by unfold t; group
      _ = _ := by rw [c.eq]; unfold z; group
  exact (E.mul_mem_cancel_left d).mp (by rw [eq]; exact f)

theorem derived (s : Shape K) (r : 18 ≤ Fintype.card I) :
    ⁅full s I,full s I⁆ = elementaryGroup s I := by
  refine le_antisymm (derived_le s r) ?_
  have h := Subgroup.commutator_mono (basic s I) (basic s I)
  rwa [perfect s (by omega : 4 < Fintype.card I)] at h

theorem maximal (Q : Subgroup (Aut I K)) (r : 18 ≤ Fintype.card I)
    (p : ⁅Q,Q⁆ = Q) (e : Q ≤ full s I) : Q ≤ elementaryGroup s I := by
  have h := Subgroup.commutator_mono e e
  rwa [p,derived s r] at h

theorem split_support [Finite K] (P : Subgroup (Aut I K)) {b : ℝ}
    (p : 0 ≤ b) (r : 27000*(1+2*b) ≤ Fintype.card I)
    (i : Real.logb (Nat.card K) (P.relIndex ⁅full s I,full s I⁆) ≤ b*(2*Fintype.card I)) :
    ∃ L : List (V I K), (L.length:ℝ) ≤ 26880*b+8 ∧ ⁅full s I,full s I⁆ ⊓ fixed L ≤ P := by
  have n : 18 ≤ Fintype.card I := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith
  rw [derived s n] at i ⊢
  exact small_index P p r i

end QIso.Hyperbolic

