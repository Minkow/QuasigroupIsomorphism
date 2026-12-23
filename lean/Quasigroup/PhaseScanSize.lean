import Quasigroup.PhaseScanRun
import Quasigroup.PhaseScanDisjoint

/-! At most one candidate per point of the enlarged orbit, counted before any deduplication or stabilizer tests. Search for the common overlap and cost per test are separate. -/
set_option autoImplicit false
namespace QIso.PhaseScan
open Subgroup Short Shifts
universe u v w
variable {n m : ℕ} [NeZero n]
set_option maxHeartbeats 650000
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
    {S : List G} {L : List (ZMod n)} {x : X}

variable [DecidableEq X] [Fintype X]

variable {g : G}

omit [NeZero n] in
theorem trials_size (F : Finset (List (ZMod n))) :
    (trials g x S F).card ≤ F.card * (overlap g S x).1 := by
  apply Finset.card_biUnion_le.trans
  refine (Finset.sum_le_sum (fun i _ => extend_size (g := g) (x := x)
    (S := S) (L := i) (overlap g S x))).trans ?_
  simp

omit [NeZero n] in
theorem count : (scan n x S).card ≤ Nat.card ↥(orbit S x) := by
  induction S with
  | nil =>
    letI : Nonempty ↥(orbit ([] : List G) x) := ⟨⟨x,start _ _⟩⟩
    rw [scan,Finset.card_singleton]
    exact Nat.card_pos
  | cons g S ih =>
    rw [scan]
    exact (Finset.card_filter_le _ _).trans ((trials_size _).trans
      ((Nat.mul_le_mul_right _ ih).trans (minimum g S x).pack))

omit [NeZero n] in
theorem examined :
    (scan n x S).card * (overlap g S x).1 ≤ Nat.card ↥(orbit (g::S) x) :=
  (Nat.mul_le_mul_right _ count).trans (minimum g S x).pack

omit [NeZero n] in
theorem survivors : (scan n x S).card ≤ Fintype.card X :=
  count.trans ((Nat.card_le_card_of_injective (fun y : ↥(orbit S x) => y.val)
    Subtype.val_injective).trans Nat.card_eq_fintype_card.le)

omit [NeZero n] in
theorem tried :
    (trials g x S (scan n x S)).card ≤ Fintype.card X :=
  (trials_size _).trans (examined.trans ((Nat.card_le_card_of_injective
    (fun y : ↥(orbit (g::S) x) => y.val) Subtype.val_injective).trans Nat.card_eq_fintype_card.le))

end QIso.PhaseScan

