import Quasigroup.FlagFrameProjection

/-! The numerical flag ledger forgets quotient coordinates. It retains each actual bit size and activity bit. Total mass telescopes on each row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
open Finset
variable {I : Type v} {A : I → Axis.{u}}

def Mark.piece (a : Mark B) : FlagBudget.Piece :=
  if a.live then .live a.slot.mass else .locked a.slot.mass

theorem Mark.weight (a : Mark B) :
    FlagBudget.weight a.piece = a.slot.mass.val := by
  unfold piece
  split <;> rfl

def row (r : Row B) : FlagBudget.Row := r.map Mark.piece

theorem Chain.mass {L U : Flat B} {r : Row B} (h : Chain L r U) :
    logOrder U = logOrder L + FlagBudget.load (row r) := by
  induction r generalizing L with
  | nil =>
    simp [show L = U from h,FlagBudget.load,row]
  | cons a r ih =>
    have e : FlagBudget.load (row (a::r)) =
      FlagBudget.weight a.piece + FlagBudget.load (row r) := rfl
    rw [ih h.2,a.slot.gain,h.1,e,Mark.weight,add_assoc]

theorem Flag.bits (f : Flag B) : FlagBudget.load (row f.entries) = logOrder B.V := by
  have t := f.valid.mass
  have zero : logOrder (⊥ : Flat B) = 0 := by
    change logOrder (⊥ : AddSubgroup B.V) = 0
    rw [logOrder,AddSubgroup.card_bot,Nat.cast_one,Real.logb_one]
  rw [zero,zero_add,logOrder,Nat.card_congr (Submodule.topEquiv (R := ZMod B.p) (M := B.V)).toEquiv] at t
  exact t.symm

namespace Atlas
variable (F : Atlas A) [Fintype I]

def record := (univ : Finset I).toList.map fun i => row (F i).entries

theorem mem_record (i : I) : row (F i).entries ∈ F.record :=
  List.mem_map.mpr ⟨i,by simp,rfl⟩

theorem length : F.record.length = Fintype.card I := by simp [record]

theorem height : FlagBudget.height F.record = ∑ i, (F i).entries.length := by
  simp [FlagBudget.height,record,List.length_flatten,List.map_map,Function.comp_def,row,
    Finset.sum_map_toList]

theorem total : FlagBudget.mass F.record = logOrder (Tuple A) := by
  have e : ∀ D : FlagBudget.Board, FlagBudget.mass D = (D.map FlagBudget.load).sum := by
    intro D
    induction D with
    | nil => rfl
    | cons L D ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      simp [FlagBudget.mass,FlagBudget.load]
  simp only [e,record,List.map_map,Function.comp_def,Flag.bits,Finset.sum_map_toList]
  rw [logOrder,Tuple,Nat.card_pi,Nat.cast_prod,Real.logb_prod _ _ (fun _ _ =>
    (Nat.cast_pos.mpr Nat.card_pos).ne')]
  rfl

end Atlas

end QIso.FlagFrame

