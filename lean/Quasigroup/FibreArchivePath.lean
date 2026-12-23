import Quasigroup.FibreArchivePass
import Quasigroup.FibreArchiveSplit
import Quasigroup.FibreSlotPass

/-! Along a descent path, only the upper quotient adds generators. Both children of a proper split remove at least one bit of active order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreArchive
open Short Schreier Glue Glue.Active Glue.Family
universe u
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 19000
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C D : Call V a b O}
open FibreDrive FibrePass
variable {T : Type u}

def block (V : Family P) (n k : ℕ) := Nat.card V.Names * n^k

structure Path (D C : Call V a b O) (n k : ℕ) where
  p : Source D C
  paid : p.B.keys.length + Nat.log2 C.activeSize * block V n k ≤
    Nat.log2 D.activeSize * block V n k
  slots : FibreSlot.Tracks p

namespace Path

def initial (C : Call V a b O) (n k : ℕ) : Path C C n k :=
  ⟨Source.start C,by change 0 + _ ≤ _; omega,FibreSlot.start C⟩

variable (q : Path D C n k)

def first (e : C.BasePass) : Path D e.next n k :=
  ⟨q.p.first e,by rw [q.p.first_length]; exact q.paid,FibreSlot.first q.slots e⟩

def axis (e : C.UnaryPass) (bad : ¬C.A.Full) : Path D e.next n k := by
  have h : Nat.log2 e.next.activeSize ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (e.decrease bad).le
  exact ⟨q.p.axis e, (Nat.add_le_add (q.p.axis_length e).le (Nat.mul_le_mul_right _ h)).trans
    q.paid,FibreSlot.axis q.slots e⟩

variable (s : C.Split) (pos : 1 < C.activeSize) (proper : ¬entire C.K)

def coarse (t : Input C T n k) (l : BatchProbe.Lift s) : Path D s.top n k := by
  obtain ⟨⟨x,_⟩,y,_⟩ := children pos proper
  have e : Active.size (upper C.K) * 2 ≤ C.activeSize :=
    (Nat.mul_le_mul_left _ y).trans_eq size_split.symm
  have u : Nat.log2 s.top.activeSize + 1 ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    have w := Nat.log_mono_right (b := 2) e
    rw [Nat.log_mul_base (by decide) (show Active.size (upper C.K) ≠ 0 by omega)] at w
    exact w
  refine ⟨q.p.coarse s l,?_,FibreSlot.coarse q.slots s l⟩
  have z := Nat.mul_le_mul_right (block V n k) u
  have a : (extra C).length ≤ block V n k := cost t
  rw [Nat.succ_mul] at z
  rw [q.p.coarse_length]
  exact le_trans (by omega) q.paid

def fine (y : C.H) (h : s.top.ok (s.q y)) : Path D (s.bottom y h) n k := by
  have v : Nat.log2 (s.bottom y h).activeSize ≤ Nat.log2 C.activeSize := by
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.log_mono_right (children pos proper).2.2.le
  exact ⟨q.p.fine s y h,(Nat.add_le_add (q.p.fine_length s y h).le
    (Nat.mul_le_mul_right _ v)).trans q.paid,FibreSlot.fine q.slots s y h⟩

end Path

end QIso.FibreArchive

