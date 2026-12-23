import Quasigroup.FibreLedgerPass

/-! An upper call uses the images of the old keys. On a successful return the preimage subgroup needs at most one additional list of coordinate generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreDrive
variable {M d per : ℕ}
variable (D : Frame C M) (s : C.Split) (l : BatchProbe.Lift s)
    (pos : 1 < C.activeSize) (proper : ¬ entire C.K) (z : Trace (top t s l) M per true)
def rejected (e : z.state = none) : Trace t M per true where
  toLog := noTop s pos proper z.toLog e
  cost := splitCost t D s.ready s.full + z.cost
  links := z.links
  paidLinks := z.paidLinks.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  short _ _ _ := Nat.zero_le _
  paidTables d u h := next (split_bound t D u h _ _)
    (z.paidTables d (u.top s) ((List.length_map _).trans_le h))

variable (y : s.Q) (L : List s.Q) (e : z.state = some (y,L))
include pos proper e in
theorem incoming (u : Room C n d) :
    (fineInput t s l z.toLog y L e).keys.length ≤ d + 2*(n*n^k) := by
  have small := z.proper (children pos proper).1.1 (u.top s)
  rw [e] at small
  have out : L.length ≤ d+n*n^k := small
  apply (FibreDrive.length t s l L (group s z.toLog y L e) _ _).trans
  exact (Nat.add_le_add out (u.axis (k := k))).trans_eq (by omega)

def accepted (v : Trace (fineInput t s l z.toLog y L e) M per true) : Trace t M per true where
  toLog := both s l pos proper z.toLog y L e v.toLog
  cost := splitCost t D s.ready s.full + (z.cost+v.cost)
  links := z.links + v.links
  paidLinks := (Nat.add_le_add z.paidLinks v.paidLinks).trans
    ((Nat.add_mul _ _ _).symm.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  short _ u _ := (sent (s.L.preimage C.B).subtype (l.pick y) v.state).trans_le
    (v.proper (children pos proper).2.1 (u.bottom s _ _))
  paidTables d u h := by
    have a := z.paidTables d (u.top s) ((List.length_map _).trans_le h)
    have b := v.paidTables d (u.bottom s _ _) (incoming t s l pos proper z y L e u)
    exact next (split_bound t D u h _ _) ((Nat.add_le_add a b).trans_eq (Nat.add_mul _ _ _).symm)
end QIso.FibreLedger

