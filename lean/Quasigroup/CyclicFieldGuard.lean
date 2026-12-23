import Quasigroup.CyclicFieldTable

/-! Reject a pair as soon as the current relation has more than one source space worth of elements. Only small sets are expanded and at most the source cardinality many expansions are made. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

def guardSize (m : ℕ) : ℕ → Finset X → Option (Finset X)
  | 0, _ => none
  | k+1,T =>
    if T.card ≤ m then
      let B := expand S T
      if B = T then some T else guardSize m k B
    else none

omit [Fintype X] in
theorem guarded {k m n : ℕ} (T : Finset X) (room : m < k + T.card) (enough : k ≤ n) :
    guardSize S m k T =
      if (grow S n T).card ≤ m then some (grow S n T) else none := by
  induction k generalizing T n with
  | zero =>
    have l := Finset.card_le_card (contains S T n)
    rw [guardSize,if_neg (by omega)]
  | succ k ih =>
    rw [guardSize]
    split
    · cases n with
      | zero => omega
      | succ n =>
        rw [grow]
        dsimp only
        by_cases e : expand S T = T
        · simp [e,show T.card ≤ m by assumption]
        · rw [if_neg e,if_neg e]
          have l : T.card < (expand S T).card := Nat.lt_of_not_ge
            (fun h => e (Finset.eq_of_subset_of_card_le (grows S T) h).symm)
          exact ih _ (by omega) (by omega)
    · have l := Finset.card_le_card (contains S T n)
      rw [if_neg (by omega)]

def relation (a b : X) :=
  guardSize S (Fintype.card X) (Fintype.card X) {(0:X × X),(a,b)}

theorem relation_eq (a b : X) :
    relation S a b = if single S a b then some (pairs S a b) else none := by
  have e : 0 < Fintype.card X := Fintype.card_pos
  have j : 0 < ({(0:X × X),(a,b)} : Finset (X × X)).card :=
    Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  have k : Fintype.card X ≤ Fintype.card (X × X) := by
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ e
  rw [relation,guarded S _ (by omega) k]
  simp only [single,decide_eq_true_eq,pairs,cyclic]
end QIso.CyclicField

