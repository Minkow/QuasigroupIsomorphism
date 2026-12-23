import Quasigroup.Basic

/-! Validate dimensions, ranges and both cancellation laws before constructing a table. Array defaults are inaccessible on accepted inputs. -/
set_option autoImplicit false
namespace QIso.Input
open Equiv
variable {n : ℕ}
abbrev Grid := Array (Array ℕ)

def row (D : Grid) (i : Fin n) := (D[i.val]?).getD #[]
def entry (D : Grid) (i j : Fin n) := ((row D i)[j.val]?).getD n

abbrev Valid (n : ℕ) (D : Grid) :=
  D.size = n ∧
  (∀ i : Fin n, (row D i).size = n) ∧
  (∀ i j : Fin n, entry D i j < n) ∧
  (∀ i x y : Fin n, entry D i x = entry D i y → x = y) ∧
  (∀ i x y : Fin n, entry D x i = entry D y i → x = y)

def make (D : Grid) (h : Valid n D) : Table (Fin n) where
  mul i j := ⟨entry D i j,h.2.2.1 i j⟩
  left i := by
    have t : Function.Injective (fun j : Fin n => (⟨entry D i j,h.2.2.1 i j⟩ : Fin n)) :=
      fun x y e => h.2.2.2.1 i x y (congrArg Fin.val e)
    exact ⟨t,Finite.injective_iff_surjective.mp t⟩
  right i := by
    have t : Function.Injective (fun j : Fin n => (⟨entry D j i,h.2.2.1 j i⟩ : Fin n)) :=
      fun x y e => h.2.2.2.2 i x y (congrArg Fin.val e)
    exact ⟨t,Finite.injective_iff_surjective.mp t⟩

def decode (n : ℕ) (D : Grid) : Option (Table (Fin n)) :=
  if h : Valid n D then some (make D h) else none

def grid (P : Table (Fin n)) : Grid :=
  Array.ofFn fun i => Array.ofFn fun j => (P.mul i j).val

theorem row_grid (P : Table (Fin n)) (i : Fin n) :
    row (grid P) i = Array.ofFn (fun j => (P.mul i j).val) := by
  simp [row,grid,i.isLt]

theorem value (P : Table (Fin n)) (i j : Fin n) :
    entry (grid P) i j = (P.mul i j).val := by
  simp [entry,row_grid,j.isLt]

theorem valid_grid (P : Table (Fin n)) : Valid n (grid P) := by
  refine ⟨Array.size_ofFn,fun i => by rw [row_grid,Array.size_ofFn],
    fun i j => by rw [value]; exact (P.mul i j).isLt,?_,?_⟩
  · intro i x y v
    rw [value,value] at v
    exact (P.left i).injective (Fin.ext v)
  intro i x y v
  rw [value,value] at v
  exact (P.right i).injective (Fin.ext v)

end QIso.Input

