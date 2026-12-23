import Quasigroup.RowCoset
import Mathlib.Data.Setoid.Basic
import Mathlib.Data.Fintype.Quotient

/-! A single refinement on points of the generated table suffices.
Keep the known subtable as a permanent class and record every witness
for each of the three operations on other points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

inductive Slot
  | product
  | first
  | second
  deriving DecidableEq

namespace Slot

def eval (P : Table α) : Slot → α → α → α
  | .product => P.mul
  | .first => fun y z => (P.Rgt y).symm z
  | .second => fun x z => (P.L x).symm z

theorem inside [Finite α] {T : Set α} (closed : P.Closed T)
    (op : Slot) {x y : α} (hx : x ∈ T) (hy : y ∈ T) : eval P op x y ∈ T := by
  cases op with
  | product => exact closed hx hy
  | first => exact (P.div_closed closed T.toFinite hx hy).2
  | second => exact (P.div_closed closed T.toFinite hx hy).1

theorem equivariant {e : α ≃ β} (iso : P.Iso Q e) (op : Slot) (x y : α) :
    e (eval P op x y) = eval Q op (e x) (e y) := by
  cases op with
  | product => exact iso _ _
  | first =>
    apply (Q.right (e x)).injective
    simp only [eval,← iso _ _,P.solve_right,Q.solve_right]
  | second =>
    apply (Q.left (e x)).injective
    rw [eval,eval,← iso,P.solve_left,Q.solve_left]

end Slot

abbrev Code (E : Setoid α) := Slot × Quotient E × Quotient E

def observe (P : Table α) (S : Set α) (E : Setoid α) (x : α) : Set (Code E) :=
  {q | x ∉ S ∧ ∃ y z, Quotient.mk E y = q.2.1 ∧ Quotient.mk E z = q.2.2 ∧
    Slot.eval P q.1 y z = x}

def refine (P : Table α) (S : Set α) (E : Setoid α) : Setoid α :=
  E ⊓ Setoid.ker (observe P S E)

def atRound (P : Table α) (S : Set α) (E : Setoid α) (j : ℕ) :=
  (refine P S)^[j] E

theorem step (P : Table α) (S : Set α) (E : Setoid α) (j : ℕ) :
    atRound P S E (j+1) = refine P S (atRound P S E j) :=
  Function.iterate_succ_apply' _ _ _

theorem finer (P : Table α) (S : Set α) (E : Setoid α) (j : ℕ) :
    atRound P S E j ≤ E := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [step]; exact inf_le_left.trans ih

def Regular (P : Table α) (S : Set α) (E : Setoid α) :=
  ∀ (op : Slot) (a b x : α), Slot.eval P op a b ∉ S → E (Slot.eval P op a b) x →
    ∃ y z, E y a ∧ E z b ∧ Slot.eval P op y z = x

theorem regular {S : Set α} {E : Setoid α} (fixed : refine P S E = E) :
    Regular P S E := by
  intro op a b x out same
  have e : refine P S E (Slot.eval P op a b) x := fixed.symm ▸ same
  have obs : observe P S E (Slot.eval P op a b) = observe P S E x := e.2
  have m : (op,Quotient.mk E a,Quotient.mk E b) ∈ observe P S E x := by
    rw [← obs]
    exact ⟨out,a,b,rfl,rfl,rfl⟩
  obtain ⟨_,y,z,p,q,t⟩ := m
  exact ⟨y,z,Quotient.exact p,Quotient.exact q,t⟩

end QIso.Glue
