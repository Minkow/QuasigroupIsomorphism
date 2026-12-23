import Quasigroup.SiftInspections
import Quasigroup.SiftMemo

/-! The number of table builds, including the initial empty one, is exactly one plus the length of the retained list. The cost counts representative entries examined while building and querying those tables. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {U : List X} {b k n q : ℕ}

def builds (U : List X) (b : ℕ) : List G → ℕ
  | [] => 1
  | g::S => builds U b S + if (memo U b S).reader.test g then 0 else 1

theorem builds_eq (U : List X) (b : ℕ) (S : List G) :
    builds U b S = (memo U b S).selected.length + 1 := by
  induction S with
  | nil => rfl
  | cons g S ih =>
    rw [builds, ih, memo,update]
    split <;> rfl

def memoCost (U : List X) (b : ℕ) : List G → ℕ
  | [] => buildCost U b ([]:List G)
  | g::S =>
    let R := memo U b S
    memoCost U b S + reads U R.reader.keys g +
      if R.reader.test g then 0 else buildCost U b (g::R.selected)

def allowance (points slots q len : ℕ) :=
  len * perSift points slots + (q+1) * perBuild points slots q

theorem spent (U : List X) (b : ℕ) (S : List G) (cap : (memo U b S).selected.length ≤ q) :
    memoCost U b S ≤ S.length*perSift U.length (U.length*b) +
      builds U b S*perBuild U.length (U.length*b) q := by
  induction S with
  | nil =>
    rw [memoCost, builds, List.length_nil,zero_mul,zero_add,one_mul]
    exact build_bound (Nat.zero_le _) _ _
  | cons g S ih =>
    have sub : (memo U b S).selected.length ≤ (memo U b (g::S)).selected.length := by
      rw [memo,update]
      split <;> simp [reset]
    have prev := ih (sub.trans cap)
    have t : reads U (memo U b S).reader.keys g ≤ perSift U.length (U.length*b) := by
      rw [kept]
      exact prepared_reads _ _ _ _
    rw [memoCost, builds, List.length_cons,Nat.succ_mul]
    by_cases e : (memo U b S).reader.test g = true
    · rw [if_pos e,if_pos e,Nat.add_zero (builds U b S)]
      omega
    · rw [if_neg e,if_neg e,Nat.succ_mul]
      rw [memo,update,if_neg e] at cap
      have v := build_bound (S := g::(memo U b S).selected) (q := q) cap U b
      omega

theorem charge (U : List X) (b : ℕ) (S : List G) (cap : (memo U b S).selected.length ≤ q) :
    memoCost U b S ≤ allowance U.length (U.length*b) q S.length := by
  refine (spent U b S cap).trans ?_
  rw [builds_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ cap)) _

end QIso.Sims

