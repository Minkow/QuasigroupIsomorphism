import Quasigroup.ScoreTest

/-! Accumulate the signed fiber totals in a single pass over the input. The statement for lists with repetitions accounts for every entry separately. -/
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
variable {X : Type u} [Fintype X] (g : X → ℤ) (q : X → ZMod n)

def atIndex (v : Vector ℤ n) (i : ZMod n) := v[i.val]'i.val_lt

def accumulate (v : Vector ℤ n) (x : X) :=
  v.set (q x).val (atIndex v (q x) + g x) (q x).val_lt

def histogram (l : List X) := l.foldl (accumulate g q) (Vector.replicate n 0)

omit [Fintype X] in
theorem index_add (v : Vector ℤ n) (x : X) (j : ZMod n) :
    atIndex (accumulate g q v x) j = atIndex v j + if q x = j then g x else 0 := by
  simp only [accumulate,atIndex,Vector.getElem_set,(ZMod.val_injective n).eq_iff]
  by_cases u : q x = j
  · subst j
    simp
  simp [u]

omit [Fintype X] in
theorem count (l : List X) (v : Vector ℤ n) (j : ZMod n) :
    atIndex (l.foldl (accumulate g q) v) j =
      atIndex v j + (l.map fun x => if q x = j then g x else 0).sum := by
  induction l generalizing v with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,ih,index_add,add_assoc]

def mass (j : ZMod n) := ∑ x with q x = j, g x

theorem histogram_eq [DecidableEq X] (l : List X) (nodup : l.Nodup) (all : ∀ x, x ∈ l)
    (j : ZMod n) : atIndex (histogram g q l) j = mass g q j := by
  have u : l.toFinset = univ := by ext; simp [all]
  rw [histogram,count,← List.sum_toFinset _ nodup,u,mass,sum_filter]
  simp [atIndex]

end QIso.Fourier.Score

