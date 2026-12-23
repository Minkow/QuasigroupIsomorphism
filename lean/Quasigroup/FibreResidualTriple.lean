import Quasigroup.FibreResidualPlan
import Quasigroup.FibreResidualCheck

/-! The screen on the residual module is an executable list of membership tests once the row operations and the image section are supplied. A failed screen has a witnessing direction. -/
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

open Tensor
variable [DecidableEq J] (P : Lift π)

def delta (g : U.answer S d) := readRows U S P g - 1

def triple (t : Fin 3 → U.answer S d) :=
  delta U S P (t 0) * delta U S P (t 1) * delta U S P (t 2)

def scan (t : Fin 3 → U.answer S d) := check L d (triple U S P t)

omit [Fintype I] [Fintype J] [∀ i, Finite (E i)] in
theorem follows (t : Fin 3 → U.answer S d) :
    Tracks (triple U S P t) ((U.representation S d (t 0) - 1) *
      (U.representation S d (t 1) - 1) * (U.representation S d (t 2) - 1)) :=
  (((known U S P (t 0)).sub Tracks.one).mul ((known U S P (t 1)).sub Tracks.one)).mul
    ((known U S P (t 2)).sub Tracks.one)

theorem scan_iff (t : Fin 3 → U.answer S d) : scan U S P t = true ↔ Test U S d t :=
  check_iff (follows U S P t)

theorem failed (t : Fin 3 → U.answer S d) :
    scan U S P t = false ↔ ∃ x ∈ directions L d, ¬∃ y, L.boundary y = triple U S P t x := by
  rw [Bool.eq_false_iff,Ne,scan,check_iff (follows U S P t),(follows U S P t).zero,←test]
  simp only [Image,LinearMap.mem_range,not_forall,exists_prop]

theorem list_iff (q : List (Fin 3 → U.answer S d)) :
    q.all (scan U S P) = true ↔ ∀ t ∈ q, Test U S d t := by
  simp only [List.all_eq_true,scan_iff]

end QIso.FibreResidual

