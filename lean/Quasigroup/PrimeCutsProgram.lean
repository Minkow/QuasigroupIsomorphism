import Quasigroup.PrimeCutsBudget
import Quasigroup.IsolationAnswer

/-! A single input to the pullback algorithm. The small-index traversal is paid for by the product of local indices. The internal cosets in the traversal need not form a Cartesian product. -/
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

variable {d z L A : ℕ}

open Carry Wiring ExplicitPosition
variable {k h W : ℕ}

variable (P : Parameters c d z L A) (R : Space d z L A W)
  (E : ∀ i, (D i).Answer (rankCut d z))
open Short Schreier Glue Shifts Wiring.Copies
variable [Finite G] {Y : Type v} [MulAction G Y] [Finite Y] [DecidableEq Y]
  (T : Board G) (V : List Y) (S : List G) (m : ℕ)

abbrev Program (W : ℕ) (Q : Finset ℕ) :=
  Isolation.Run (J := row D E) (C := component D E)
    (board D E) Q (axes D E) T V S
    (A*d^2) (allowance A z) m (L*d) (2^(height L A W d z)) (arity (slope L A W z)) (W*d)

omit [Finite G] in
theorem cap (hm : 0 < m) : Separation.Cap (primes D) m := by
  refine ⟨?_,hm⟩
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | hi
  · decide
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
  exact Fact.out

include P in
theorem branches_bound (vol : volume D ≤ 2^(L*d)) :
    (∏ i, (board D E i).cut.index) ≤ 2^(2*L*d^2/z) :=
  (pieces E vol).trans (Nat.pow_le_pow_right (by decide) P.exponent_price)

omit [Finite G] in
include P in
theorem depth_bound (vol : volume D ≤ 2^(L*d)) :
    81*(Fintype.card (rows D E)*Corners.classCap (allowance A z)+1)^4 ≤
      recursion L A z := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add_right (Nat.mul_le_mul
    ((flat_order D E).le.trans (P.number ((few E).trans (dimensions vol)))) (classes _)) _

variable (vol : volume D ≤ 2^(L*d)) {Q : Finset ℕ}
  (seed : Sims.Base (⊤ : Subgroup G) V) (degree : Nat.card Y ≤ m)
  (gen : groupOf S = ⊤) (mp : Separation.Cap Q m) (first : T.weight (Q.card*m) ≤ 2^(W*d))
include P R vol seed degree gen mp first

omit [Finite G] [Finite Y] [DecidableEq Y] in
theorem program (ok : Feasible (J := row D E) (C := component D E)
    (board D E) Q (A*d^2) (allowance A z)) :
    Nonempty (Program D E T V S m (L := L) (A := A) W Q) := by
  obtain ⟨F,hF⟩ := supports_all D P R E
  exact ⟨{
    localData := ok
    base := seed
    degree := degree
    generators := gen
    cap := mp
    order := Finset.univ.toList
    complete := by simp
    check := fun i x => decide (x ∈ (board D E i).cut)
    detects := by simp
    list := F
    arity := hF
    budget := budget D P R E vol
    first := first
    last := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (depth_bound D P E vol))
  }⟩

end QIso.PrimeCuts

