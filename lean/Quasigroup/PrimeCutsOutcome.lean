import Quasigroup.PrimeCutsMatrices

/-! The same local choices support the series and the transport answer. A branch is counted even when it fails. The bound is on branches, not on their bit cost. -/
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
variable [Finite G] (T : Board G) (Y : Type v) [MulAction G Y]
  [Finite Y] [DecidableEq Y] {H : ℕ}

variable {D T Y} {W m : ℕ} {Q : Finset ℕ}

theorem Certified.outcome (u : Certified D T Y Q d z L A W m)
    (par : Parameters c d z L A) (vol : volume D ≤ 2^(L*d)) :
    ∃ (E : ∀ i, (D i).Answer (rankCut d z))
      (V : List Y) (S : List G) (U : Program D E T V S m (L := L) (A := A) W Q),
      (∏ i, (board D E i).cut.index) ≤ 2^(2*L*d^2/z) ∧
      Function.Surjective (map D E) ∧ IsSolvable (map D E).ker ∧
      Gap (kernel D) ((map D E).ker.map (joint (board D E)).subtype) ∧
      Nonempty (Series (map D E) (A*d^2) (length D E (allowance A z)) Q) ∧
      9^length D E (allowance A z) ≤ recursion L A z ∧
      (∀ ops : ∀ t, U.Data t, Run.Spec T (2^(2*L*d^2/z)) (A*d^2)
        (U.branches ops) (U.result ops).val) ∧
      ((U.result U.reference).val = none ↔ ¬∃ g, T.Match g) := by
  obtain ⟨V,S,E,U,_,_,tests,ans⟩ := u
  have mass : Nat.card (joint (board D E)) < 2^(A*d^2+1) :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
      (U.localData.mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have endpoint := U.localData.localInputs.arrive _ mass
  have n := (few E).trans (dimensions vol)
  rw [←flat_order D E] at n
  refine ⟨E,V,S,U,branches_bound D par E vol,flat_sur _ U.localData.result.onto,
    U.localData.soluble,flat_gap D E,⟨of_endpoint endpoint⟩,layers par E n,tests.1,?_⟩
  have a := ans.1
  cases h : (U.result U.reference).val with
  | none =>
    rw [h] at a
    exact iff_of_true rfl (Reply.rejected.mp a)
  | some e =>
    rw [h] at a
    exact iff_of_false (by simp) (fun s => s ⟨e.1,Reply.contains a⟩)

end QIso.PrimeCuts

