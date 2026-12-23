import Quasigroup.KernelScanExtend

/-! Store the current sift table for the stability test and the commutator computation. Both loops are extensionally equal to their specification, including order of keys. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation NormalList
universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    (U : List X) (m : ℕ) (S : List G) (b : ℕ)
set_option maxHeartbeats 650000

def untilStable : ℕ → List G → List G
  | 0,T => T
  | n+1,T =>
    let L := next U m S b T
    if T.all L.reader.test then T else untilStable n L.selected

theorem until_eq (n : ℕ) (T : List G) :
    untilStable U m S b n T = (halt (Sims.member U m) S b n T).2 := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [untilStable,halt,next_eq]
    dsimp only
    have e (L : List G) : (Sims.reset U m L).reader.test = fun g => Sims.member U m g L := rfl
    rw [e]
    split
    · rfl
    exact ih _

def stableKeys :=
  untilStable U m S b b (Sims.memo U m S).selected

theorem stable_eq : stableKeys U m S b = NormalList.fast (Sims.member U m) S b := by
  rw [stableKeys,Sims.chosen,until_eq]
  rfl

def strip : ℕ → List G → List (List G)
  | 0,_ => []
  | n+1,T =>
    if clear (Sims.member U m) T then []
    else T::strip n (next U m S b T).selected

theorem strip_eq (n : ℕ) (T : List G) :
    strip U m S b n T = chain (Sims.member U m) S b n T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    rw [strip,chain,next_eq,ih]
    rfl

end QIso.KernelScan

