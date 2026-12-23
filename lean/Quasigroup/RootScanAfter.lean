import Quasigroup.RootScanMeter
import Quasigroup.PrimeCutsOutcome
import Quasigroup.PrimeCutsSource

/-! Record the consequences for precisely the program whose initial lists were calculated. The continuation operations themselves are separate hypotheses. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.RootScan
open Subgroup Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
universe u
open FlagScan Finest
open SmallMove PrimeCuts
variable {G : Type u} [Group G] [Finite G] {c d z L : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {I : Type u} [Fintype I] (D : I → Input G) (A : ∀ i, Deck (D i).V)
open Isolation
open Separation Carry Wiring ExplicitPosition
open Short Schreier Glue Shifts Wiring.Copies
variable {B H : ℕ} (r : Room c L d z) (law : PrimitiveInput.{u} c)
    (P : Parameters c d z L B)
    (S : List G) (gen : groupOf S = ⊤) (mass : PrimeCuts.volume D ≤ 2^(L*d))
    (order : List I) (all : ∀ i, i ∈ order) (unique : order.Nodup)
universe v
variable {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] (U : List Y) (m : ℕ)
    (T : Board G) (size : Nat.card G ≤ 2^(B*d^2))
variable (E : ∀ i, (D i).Answer (rankCut d z)) {W : ℕ} {Q : Finset ℕ}
    (F : Program D E T U (trimList U m S) m (L := L) (A := B) W Q)

structure After : Prop where
  branches : (∏ i, (board D E i).cut.index) ≤ 2^(2*L*d^2/z)
  sur : Function.Surjective (PrimeCuts.map D E)
  soluble : IsSolvable (PrimeCuts.map D E).ker
  excess : Gap (kernel D) ((PrimeCuts.map D E).ker.map (joint (board D E)).subtype)
  chain : Nonempty (Series (PrimeCuts.map D E) (B*d^2) (PrimeCuts.length D E (allowance B z)) Q)
  limit : 9^PrimeCuts.length D E (allowance B z) ≤ recursion L B z
  valid : Tested D E T U (trimList U m S) m Q F
  negative : (F.result F.reference).val = none ↔ ¬∃ g, T.Match g

include mass P in
theorem after (h : Tested D E T U (trimList U m S) m Q F) :
    After D S U m T E F := by
  have small : Nat.card (joint (board D E)) < 2^(B*d^2+1) :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
      (F.localData.mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
  have endpoint := F.localData.localInputs.arrive _ small
  have n := (few E).trans (dimensions mass)
  rw [←flat_order D E] at n
  refine ⟨branches_bound D P E mass,flat_sur _ F.localData.result.onto,F.localData.soluble,
    flat_gap D E,⟨of_endpoint endpoint⟩,layers P E n,h,?_⟩
  have a := (h.1 F.reference).1
  cases v : (F.result F.reference).val with
  | none =>
    rw [v] at a
    exact iff_of_true rfl (Reply.rejected.mp a)
  | some e =>
    rw [v] at a
    exact iff_of_false (by simp) (fun s => s ⟨e.1,Reply.contains a⟩)

end QIso.RootScan

