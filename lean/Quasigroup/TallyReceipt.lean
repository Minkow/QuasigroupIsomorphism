import Quasigroup.TallyFirst
import Quasigroup.TallyEvent

/-! One receipt per expanded vertex, with a list of all point and pair tests and one common register system for those tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
open Stack

structure Receipt (α : Type u) where
  fee : ℕ
  log : List (Sweep.Call α)
  length : log.length ≤ fee

def Batch.receipt (B : Batch D Q) : Receipt α := ⟨B.spent,B.log,B.length⟩

def finish (α : Type u) : Receipt α := ⟨1,[],Nat.zero_le _⟩

def Registers (s : Stack.Scale) (n : ℕ) (l : List Axis.{u}) :=
  (l.length:ℝ) ≤ 2*s.z ∧ (dimensions l:ℝ) ≤ 2*s.d ∧
  (l.map (fun i => (i.dim:ℝ)*Real.logb 2 i.p)).sum ≤ 2*s.d ∧
  cells l+1 ≤ n^2+l.length ∧ Real.logb 2 (conductor l) ≤ 50*s.z^2

def Valid (s : Stack.Scale) (n z : ℕ) (r : Receipt α) :=
  r.fee ≤ allowance n z ∧
    ∃ l : List Axis.{u}, Registers s n l ∧ ∀ c ∈ r.log, priced s l n z c

variable (b : Setup α n z s)
include b

theorem valid {l : List Axis.{u}} {d : ℝ} (f : Fits s d l) (h : d ≤ s.d)
    (B : Batch D Q) (ok : B.Good s l n z) :
    Valid s n z B.receipt := by
  obtain ⟨w,a,p⟩ := f.total h
  obtain ⟨i,v⟩ := B.bound ok
  exact ⟨i,l,⟨a,(rank_bound l).trans w,(weighted l).trans_le w,
    positions l n b.positive (b.d_eq ▸ w),(distinct l).trans p⟩,v⟩

theorem finishing : Valid s n z (finish α) := by
  have h := (Fits.empty.{u} s (le_refl (0:ℝ))).total s.dpos.le
  exact ⟨by dsimp [finish,allowance]; omega,[],
    ⟨h.2.1,(rank_bound _).trans h.1,(weighted _).trans_le h.1,
      positions _ n b.positive (b.d_eq ▸ h.1),(distinct _).trans h.2.2⟩,
    fun _ m => (List.not_mem_nil m).elim⟩

end QIso.Follow.Tally

