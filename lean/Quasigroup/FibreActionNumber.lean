import Quasigroup.FibreActionLabels

/-! Use natural numbers as keys. A table lookup tests the old key once, with no repeated calls to equality on old labels inside the search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Equiv FlagScan
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {X Y : Type u}
structure Number (X : Type u) where
  key : X → ℕ
  unique : Function.Injective key

namespace Number
variable (D : Deck X) (r : Number X)

def first : Number X := by
  letI := D.dec
  let f (x : X) : Fin D.entries.length :=
    ⟨D.entries.idxOf x,List.idxOf_lt_length_iff.mpr (D.all x)⟩
  have h : Function.LeftInverse D.entries.get f := fun _ => List.getElem_idxOf _
  exact ⟨fun x => (f x).val,fun _ _ eq => h.injective (Fin.ext eq)⟩

def dec : DecidableEq X :=
  fun x y => decidable_of_iff (r.key x = r.key y) r.unique.eq_iff

def read : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (a,b)::L, n => if a = n then b else read L n

variable (f : X → ℕ)

def rows (L : List X) := L.map fun x => (r.key x,f x)

theorem lookup {x : X} {L : List X} (p : x ∈ L) : read (r.rows f L) (r.key x) = f x := by
  induction L with
  | nil => simp at p
  | cons y L ih =>
    rw [rows,List.map_cons,read]
    split
    · rename_i e
      exact congrArg f (r.unique e)
    rename_i e
    exact ih ((List.mem_cons.mp p).resolve_left fun q => e (congrArg r.key q.symm))

theorem count : (r.rows f D.entries).length = Nat.card X := by
  rw [rows,List.length_map,alphabet_size]
end Number
end QIso.FibreAction

