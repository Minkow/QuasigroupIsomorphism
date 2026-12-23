import Quasigroup.KernelScanStop
import Quasigroup.SiftMemo

/-! Reuse one membership table throughout a sweep. A new table is built only when a missing conjugate is actually inserted. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation NormalList
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    (U : List X) (m : ℕ) (S : List G) (b : ℕ)
set_option maxHeartbeats 650000

def missingKey (R : Sims.Memo G X) : Option G :=
  (sweep S R.selected).find? (fun x => !R.reader.test x)

def extendKeys : ℕ → Sims.Memo G X → Sims.Memo G X
  | 0,R => R
  | n+1,R =>
    match missingKey S R with
    | none => R
    | some g => extendKeys n (Sims.reset U m (g::R.selected))

theorem extended (n : ℕ) (T : List G) :
    extendKeys U m S n (Sims.reset U m T) =
      Sims.reset U m (NormalList.extend (Sims.member U m) S n T) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [extendKeys,NormalList.extend]
    change (match missing (Sims.member U m) S T with
      | none => Sims.reset U m T
      | some g => extendKeys U m S n (Sims.reset U m (g::T))) = _
    cases missing (Sims.member U m) S T
    · rfl
    exact ih _

def next (T : List G) :=
  extendKeys U m S b (Sims.memo U m (NormalList.pairs T))

theorem next_eq (T : List G) :
    next U m S b T = Sims.reset U m (derive (Sims.member U m) S b T) := by
  rw [next,Sims.memo_eq,extended]
  rfl

end QIso.KernelScan

