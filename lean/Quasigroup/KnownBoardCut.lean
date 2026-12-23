import Quasigroup.KnownBoardApply
import Quasigroup.NormalGateCompiled

/-! Make the matrix kernel soluble using generator defects. Only the proof of the index bound invokes the action on the socle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16800

open Isolation

def subgroup : Subgroup D.joint :=
  (NormalGate.restriction law.pair D.matrices.ker).choose

theorem hidden : NormalGate.Restriction D.matrices.ker (subgroup D law) :=
  (NormalGate.restriction law.pair D.matrices.ker).choose_spec.1

theorem normal : (subgroup D law).Normal := (hidden D law).normal

theorem on_tuples : NormalGate.Restriction (matrices D).ker (subgroup D law) := by
  have e : (matrices D).ker = D.matrices.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker]
    change rowMap l (D.matrices g) = 1 ↔ _
    rw [←map_one (rowMap l),(faithful l).eq_iff]
  rw [e]
  exact hidden D law

theorem old : IsSolvable (start (inside D (subgroup D law))) :=
  soluble _ _ (hidden D law).soluble

def surcharge (x : ℝ) := x * (2 + Real.logb 2 (2+x))

theorem index : Real.logb 2 (subgroup D law).index ≤ surcharge (xi D.matrices.ker) :=
  (NormalGate.restriction law.pair D.matrices.ker).choose_spec.2

variable [MulAction G α] [Finite α] (V : List α)
    (ok : Sims.Base (⊤ : Subgroup G) V)
    (S : List D.joint) (gen : groupOf S = ⊤)

def member : D.joint → List D.joint → Bool := letI := action D α
              Sims.member (base l V) (Nat.card (Domain α l))

omit [Finite G] in
include ok in
theorem yes (g : D.joint) (L : List D.joint) : member D V g L = true ↔ g ∈ groupOf L := by
  letI := action D α
  exact Sims.decides le_rfl (based D V ok) _ _

def test : D.joint → Bool :=
  letI := action D α
  NormalGate.probe (matrices D) (MatrixMeet.first (axes l)) (base l V)
    (Nat.card (Tuple (axes l))) (Nat.card (Domain α l)) S

include ok gen in
theorem test_iff (g : D.joint) : test D V S g = true ↔ g ∈ subgroup D law := by
  letI := action D α
  exact NormalGate.recognizes (matrices D) _ _ _ _ le_rfl le_rfl (MatrixMeet.first_ok _)
    (based D V ok) gen (on_tuples D law) g

def tour : Tour (subgroup D law) (subgroup D law).index :=
  letI := action D α
  NormalGate.compiled (matrices D) _ _ _ _ le_rfl le_rfl (MatrixMeet.first_ok _)
    (based D V ok) gen (on_tuples D law)

theorem tour_erased :
    letI := action D α
    (tour D law V ok S gen).lists = NormalGate.scan (matrices D)
      (MatrixMeet.first (axes l)) (base l V)
      (Nat.card (Tuple (axes l))) (Nat.card (Domain α l)) S := by
  letI := action D α
  exact NormalGate.erased (matrices D) _ _ _ _ le_rfl le_rfl (MatrixMeet.first_ok _)
    (based D V ok) gen (on_tuples D law)

end QIso.KnownBoard

