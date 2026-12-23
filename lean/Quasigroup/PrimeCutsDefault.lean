import Quasigroup.PrimeCutsProgram

/-! Correctness, branch count and generator length for every compatible choice of the internal operations. The default choices give mathematical existence without efficiency. -/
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

variable (Q : Finset ℕ)

def Tested (U : Program D E T V S m (L := L) (A := A) W Q) : Prop :=
  (∀ ops : ∀ t, U.Data t, Run.Spec T (2^(2*L*d^2/z)) (A*d^2)
    (U.branches ops) (U.result ops).val) ∧ U.split.keys.length ≤ A*d^2

include P in
theorem tested (v : volume D ≤ 2^(L*d))
    (U : Program D E T V S m (L := L) (A := A) W Q) : Tested D E T V S m Q U := by
  refine ⟨?_,(U.default_answer).2⟩
  intro ops
  obtain ⟨h,n,s,t⟩ := U.verified ops
  have u := branches_bound D P E v
  exact ⟨h,n.trans u,s,fun x W e => (t x W e).trans (Nat.mul_le_mul_right _ u)⟩

variable (vol : volume D ≤ 2^(L*d))
  (seed : Sims.Base (⊤ : Subgroup G) V) (degree : Nat.card Y ≤ m)
  (gen : groupOf S = ⊤) (mp : Separation.Cap Q m) (first : T.weight (Q.card*m) ≤ 2^(W*d))
include P R vol seed degree gen mp first

theorem default_run (facts : PrimitiveInput.{u} c)
    (feasible : ∀ F : ∀ i, (D i).Answer (rankCut d z),
      Feasible (J := row D F) (C := component D F) (board D F) Q (A*d^2) (allowance A z)) :
    ∃ (E : ∀ i, (D i).Answer (rankCut d z))
      (U : Program D E T V S m (L := L) (A := A) W Q),
    Tested D E T V S m Q U ∧ Run.Spec T (2^(2*L*d^2/z)) (A*d^2)
      (U.branches U.reference) (U.result U.reference).val := by
  obtain ⟨E⟩ := supply vol facts ((by decide : 19 ≤ 43).trans P.high) P.fit
  obtain ⟨U⟩ := program D P R E T V S m vol seed degree gen mp first (feasible E)
  have h := tested D P E T V S m Q vol U
  exact ⟨E,U,h,h.1 U.reference⟩

end QIso.PrimeCuts

