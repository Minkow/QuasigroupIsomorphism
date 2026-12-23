import Supplement.Verification.Latin
import Supplement.Verification.Read
import Supplement.AllOrders.Colors

/-!
# One verification bound on both sides of the threshold

The two summands cover reports and record inspection respectively.
Charges count the specified operations. Bit lengths of group elements
and record-independent input decoding costs are outside the account.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Verification
open Equiv Schreier KnownBoard Latin AllOrders
universe u v
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
set_option maxHeartbeats 4400000

structure Monitor {A : Type} (m : Meter) (o : Output A) (b : ℝ) where
  account : Account o.reader
  same : account.meter = m
  bound : (account.count : ℝ) ≤ 2*b

variable {n k : ℕ} (D : Cut k)
  {A : Type} [Fintype A] {N l : ℕ} (e : A ≃ Fin N) (F : Goal (Perm A)) (x : ℕ)
  (fast : FibreScale.Ready n 40 Rebuilt.saving →
    3*(k+1) ≤ NameBoard.width n Rebuilt.saving → Output A)
  (run : FibreScale.Ready n 40 Rebuilt.saving →
    3*(k+1) ≤ NameBoard.width n Rebuilt.saving → Meter)

def dispatch (hn : 0 < n) (budget : Direct.budget N l x ≤ reserve k n)
    (ok : ∀ w room, Monitor (run w room) (fast w room) (Rebuilt.limit n 40 Rebuilt.saving)) :
    Monitor (Read.select D F x run) (D.dispatch e F x fast) (D.bound n) := by
  rw [Cut.dispatch,Read.select]
  split
  · rename_i t
    let a := ok (D.high n t).1 (D.high n t).2
    exact ⟨a.account,a.same,a.bound.trans
      (mul_le_mul_of_nonneg_left (D.large_bound hn) (by norm_num))⟩
  rename_i t
  have small := ((Nat.cast_le (α := ℝ)).mpr ((direct_count F x e l).trans budget)).trans
    (D.small_bound hn (lt_of_not_ge t))
  exact ⟨direct F x,rfl,small.trans (le_mul_of_one_le_left
    ((Nat.cast_nonneg _).trans small) (by norm_num))⟩

variable (law : Laws.{0} 40) (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)
  {I : Type u} (r : I → ℕ) {C : I → Type v}

def table (hn : 0 < n) : Monitor (Read.table D law P Q) (tables D law P Q) (D.bound n) := by
  unfold tables Read.table
  apply dispatch (l := Mode.childLimit n) _ _ _ _ _ _ hn
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  intro w _
  refine ⟨plain law w P Q,rfl,?_⟩
  simpa only [Nat.cast_one,mul_one] using
    plain_weighted law w P Q (r := 1) (by nlinarith [w.core.big])

def square : Monitor (Read.square D law P Q a m) (squares D law P Q a m) (D.bound n) := by
  unfold squares Read.square
  apply dispatch (l := Mode.finalLimit n) _ _ _ _ _ _ (Nat.zero_le a.1.val |>.trans_lt a.1.isLt)
  · exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _)
  intro w _
  exact ⟨plainLatin law w P Q a m,rfl,plain_latin_bound law w P Q a m⟩

def coloredTable (hn : 0 < n) (f h : Colors.Tables (Fin n) r C) :
    Monitor (Read.coloredTable D law P Q r f h) (coloredTables D law P Q r f h) (D.bound n) := by
  unfold coloredTables Read.coloredTable namedTables Read.namedTable
  apply dispatch (l := Mode.childLimit n) _ _ _ _ _ _ hn
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  intro w room
  let cap := Colors.ordinary_capacity w.core.big room
  let s := Colors.sourceRanks r f h k
  let t := Colors.targetRanks r f h k
  refine ⟨colored law w P Q s t cap,rfl,?_⟩
  simpa only [Nat.cast_one,mul_one] using
    color_weighted law w P Q s t cap (r := 1) (by nlinarith [w.core.big])

def coloredSquare (f h : Colors.Tables (Point (Fin n)) r C) :
    Monitor (Read.coloredSquare D law P Q a m r f h) (coloredSquares D law P Q a m r f h) (D.bound n) := by
  unfold coloredSquares Read.coloredSquare namedSquares Read.namedSquare
  apply dispatch (l := Mode.finalLimit n) _ _ _ _ _ _ (Nat.zero_le a.1.val |>.trans_lt a.1.isLt)
  · exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _)
  intro w room
  let cap := Colors.tagged_capacity w.core.big room
  let s := Colors.sourceRanks r f h k
  let t := Colors.targetRanks r f h k
  exact ⟨coloredLatin law w P Q a m s t cap,rfl,colored_latin_bound law w P Q a m s t cap⟩

end QIso.Supplement.Verification
