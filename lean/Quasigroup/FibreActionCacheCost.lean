import Quasigroup.FibreActionCache
import Quasigroup.FibreActionVisits

/-! Charge one search per old label. For each search, follow the prefix of the old listing up to the first successful orbit test. A later lookup examines only integer keys. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)
open Short
variable (L : List H) (p : groupOf L = N)
def prefixTests (x : B.X) : List B.X → ℕ
  | [] => 0
  | y::ys => tests B L y + if hit B L y x then 0 else prefixTests x ys

theorem prefix_bound (x : B.X) (ys : List B.X) : prefixTests B L x ys ≤
    ys.length * tourFee B.degree L.length := by
  induction ys with
  | nil => simp [prefixTests]
  | cons y ys ih =>
    rw [prefixTests,List.length_cons,Nat.succ_mul,add_comm (ys.length*_)]
    refine Nat.add_le_add (visits B L y) ?_
    split
    · exact Nat.zero_le _
    exact ih

def fillTests := (B.labels.entries.map fun x => prefixTests B L x B.labels.entries).sum

theorem fill_bound : fillTests B L ≤ B.degree * (B.degree * tourFee B.degree L.length) := by
  have e : B.labels.entries.length = B.degree := alphabet_size _
  suffices ∀ ys : List B.X, (ys.map fun x => prefixTests B L x B.labels.entries).sum ≤
      ys.length * (B.degree * tourFee B.degree L.length) from
    (this B.labels.entries).trans_eq (by rw [e])
  intro ys
  induction ys with
  | nil => simp
  | cons y ys ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm (ys.length*_)]
    exact Nat.add_le_add ((prefix_bound B L y _).trans_eq (by rw [e])) ih

def reads : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (a,_)::xs, y => 1 + if a = y then 0 else reads xs y

theorem lookup_bound (z : ℕ) : reads (fill B N L p).rows z ≤ B.degree := by
  rw [← filled B N L p]
  generalize (fill B N L p).rows = R
  induction R with
  | nil => exact le_rfl
  | cons x R ih =>
    rw [reads,List.length_cons]
    split <;> omega
end QIso.FibreAction

