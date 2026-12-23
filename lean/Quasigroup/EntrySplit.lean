import Quasigroup.EntryMap

/-! A retraction onto any invariant additive subgroup of matrices
with entries in a ring containing a finite field. Only the acting
elementary coefficients are taken from the field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

def fixedPart (ρ : K →+* E) (U : AddSubgroup (Matrix N N E)) : AddSubgroup (Matrix N N E) where
  carrier := {Z | Z ∈ U ∧ ∀ i j, i ≠ j → ∀ a : K, diff (single i j (ρ a)) Z = 0}
  zero_mem' := ⟨U.zero_mem,fun _ _ _ _ => diff_zero _⟩
  add_mem' := by
    rintro X Y ⟨x,s⟩ ⟨y,t⟩
    exact ⟨U.add_mem x y,fun i j h a => by rw [diff_add,s i j h,t i j h,zero_add]⟩
  neg_mem' := by
    rintro X ⟨x,s⟩
    exact ⟨U.neg_mem x,fun i j h a => by rw [←zero_sub,diff_sub,diff_zero,s i j h,sub_zero]⟩

structure Equivariant (ρ : K →+* E) (U : AddSubgroup (Matrix N N E)) extends Retract U where
  preserves : ∀ i j, i ≠ j → ∀ (a : K) Z, f (diff (single i j (ρ a)) Z) =
    diff (single i j (ρ a)) (f Z)

namespace BimoduleMap
variable (f : BimoduleMap ρ (entries U)) (h : Closed ρ U) (big : 5 ≤ Fintype.card N)
    [Fintype K] [CharP K p] [Module (ZMod p) E] (rank : ¬ p ∣ Nat.card N)

include h big rank
theorem recovers {Z : Matrix N N E} (t : Z ∈ U) :
    f.applyAll Z - centralTrace ρ p (f.applyAll Z) = Z - centralTrace ρ p Z := by
  have e := (f.lost h big t).recover big rank
  rw [map_sub] at e
  apply sub_eq_zero.mp
  calc
    _ = (centralTrace ρ p Z - centralTrace ρ p (f.applyAll Z)) - (Z - f.applyAll Z) := by abel
    _ = 0 := sub_eq_zero.mpr e

include f in
theorem fixed_in {Z : Matrix N N E} (t : Z ∈ U) :
    centralTrace ρ p Z ∈ fixedPart ρ U := by
  have a := f.residual_image h big rank Z
  rw [f.recovers h big rank t] at a
  exact ⟨by simpa only [sub_sub_cancel] using U.sub_mem t a,
    fun i j ij a => central_fixed ρ p ij a Z⟩

end BimoduleMap

def Closed.split (h : Closed ρ U) (big : 5 ≤ Fintype.card N) (p : ℕ) [Fact p.Prime]
    [Fintype K] [CharP K p] [Module (ZMod p) E] (rank : ¬ p ∣ Nat.card N) : Equivariant ρ U := by
  let A := h.retract big p
  let B := projection p (fixedPart ρ U)
  let Q : Matrix N N E →+ Matrix N N E := centralTrace ρ p
  let R := A.applyAll
  refine ⟨⟨R - Q.comp R + B.f.comp Q,?_,?_⟩,?_⟩
  · intro Z
    exact U.add_mem (A.residual_image h big rank Z) (B.into (Q Z)).1
  · intro Z t
    change R Z - Q (R Z) + B.f (Q Z) = Z
    rw [B.same _ (A.fixed_in h big rank t)]
    exact (congrArg (· + Q Z) (A.recovers h big rank t)).trans (sub_add_cancel _ _)
  intro i j ij a Z
  let X := single i j (ρ a)
  change A.applyAll (diff X Z) - Q (A.applyAll (diff X Z)) + B.f (Q (diff X Z)) =
    diff X (R Z - Q (R Z) + B.f (Q Z))
  unfold X Q
  rw [A.apply_diff,central_diff ρ p ij,central_diff ρ p ij,map_zero,sub_zero,add_zero,
    diff_add,diff_sub,central_fixed ρ p ij,(B.into _).2 i j ij,sub_zero,add_zero]

end QIso.Coefficient
