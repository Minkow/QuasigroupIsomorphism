import Quasigroup.FibreResidualTrack
import Quasigroup.FibreResidualSpan

/-! Test a vanished operator by homogeneous elimination and image membership. Solubility and the triple-difference screen can use the very same list of directions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Equiv Short Schreier Finset Module
universe u
variable {I J H G : Type u} [Group H] [Group G] {π : H →* G}
    {p : ℕ} [Fact p.Prime] {E : I → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module (ZMod p) (E i)] {N : Kernel E π} {strip : J → Finset I}
    {L : Rows (ZMod p) E strip} (U : Laws N L) (S : Slots N p)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000

open Laws

open FibreWindow Elimination
variable [Fintype I] [Fintype J] [DecidableEq I] [∀ i, Finite (E i)]
    {d : ℕ}

def check (L : Rows (ZMod p) E strip) (d : ℕ) (A : End (ZMod p) (Space L.D)) :=
  (directions L d).all fun x => (Dense.solve (FibreLinear.matrix L (A x))).isSome

theorem check_iff {A : End (ZMod p) (Space L.D)} {f : End (ZMod p) (Rest L d)}
    (q : Tracks A f) : check L d A = true ↔ f = 0 := by
  rw [check,List.all_eq_true,q.zero,←test]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro _
  rw [Option.isSome_iff_ne_none,Ne,FibreLinear.empty_iff,not_not]
  rfl

variable [DecidableEq J] (P : Lift π)

def sectionAt (g : U.answer S d) : H := P.up ⟨g.val,(U.rep S d g).imp fun _ h => h.1⟩

omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] in
theorem covers (g : U.answer S d) : π (sectionAt U S P g) = g.val :=
  congrArg Subtype.val (P.right ⟨g.val,(U.rep S d g).imp fun _ h => h.1⟩)

def readRows (g : U.answer S d) := U.onD (sectionAt U S P g)

omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] in
theorem known (g : U.answer S d) :
    Tracks (readRows U S P g) (U.representation S d g) := by
  rw [readRows,←rows_at U S d g (covers U S P g)]
  exact tracks U S g

def trivial (g : U.answer S d) := check L d (readRows U S P g - 1)

theorem trivial_iff (g : U.answer S d) :
    trivial U S P g = true ↔ U.representation S d g = 1 := by
  rw [trivial,check_iff ((known U S P g).sub Tracks.one),sub_eq_zero]

end QIso.FibreResidual

