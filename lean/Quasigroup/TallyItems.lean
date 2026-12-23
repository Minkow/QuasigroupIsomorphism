import Quasigroup.TallySlots

/-! Attach an account to each proposed child, including proposals later discarded by a size test. Log all ordinary color requests and separately count the nodes in joint comparisons. -/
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

structure Item (D : Config P) (Q : Table α) where
  value : View D Q
  trials : ℕ
  log : List (Sweep.Call α)
  inner : ℕ

def load (n z : ℕ) :=
  1 + n*n + (n*(n*(n+2))+2) + (3+6*((n+1)*z^6*n))

def priced (s : Stack.Scale) (l : List Axis.{u}) (n z : ℕ) (c : Sweep.Call α) :=
  (Nat.card c.positions ≤ (n+n^2)^2 ∧ Nat.card c.target ≤ (n+n^2)^2) ∧
    Budget l (price n z) s.d c.input

namespace Item
omit [Fintype α]

def charge (x : Item D Q) := 1 + x.trials + x.log.length + x.inner

def Good (s : Stack.Scale) (l : List Axis.{u}) (n z : ℕ) (x : Item D Q) :=
  x.charge ≤ load n z ∧ ∀ c ∈ x.log, priced s l n z c

def simple (v : View D Q) : Item D Q := ⟨v,0,[],0⟩

theorem plain (v : View D Q) {l : List Axis.{u}} :
    Good s l n z (simple v) := by
  simp only [Good,simple,charge,List.length_nil,load]
  exact ⟨by omega,fun _ h => (List.not_mem_nil h).elim⟩

def compare (v : View D Q) (m : ℕ) : Item D Q := ⟨v,0,[],m⟩

theorem joint (v : View D Q) {l : List Axis.{u}} {m : ℕ}
    (u : m ≤ 3+6*((n+1)*z^6*n)) : Good s l n z (compare v m) := by
  simp only [Good,compare,charge,List.length_nil,load]
  exact ⟨by omega,fun _ h => (List.not_mem_nil h).elim⟩

end Item

end QIso.Follow.Tally

