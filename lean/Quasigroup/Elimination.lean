import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Incremental linear elimination. A flat is stored by a center and a list
of directions. Columns can be packed vectors or another faithful storage type. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

structure Flat (C : Type v) where
  center : C
  dirs : List C
  deriving Repr

structure Row (K C : Type*) where
  read : C → K
  rhs : K

variable (add : C → K → C → C)

def update (r : Row K C) (D : Flat C) (y : C) : Flat C :=
  let a := (r.read y)⁻¹
  let b := (r.rhs - r.read D.center) * a
  ⟨add D.center b y, D.dirs.map fun x => add x (-(r.read x * a)) y⟩

variable [DecidableEq K]

def pivot (r : Row K C) (D : Flat C) : Option C :=
  D.dirs.find? (fun x => decide (r.read x ≠ 0))

def step (r : Row K C) (D : Flat C) : Option (Flat C) :=
  match pivot r D with
  | some y => some (update add r D y)
  | none => if r.read D.center = r.rhs then some D else none

def run : List (Row K C) → Flat C → Option (Flat C)
  | [],D => some D
  | r :: rs,D => (step add r D).bind (run rs)

variable {r : Row K C} {D E : Flat C} {y : C}

theorem picked (e : pivot r D = some y) : y ∈ D.dirs ∧ r.read y ≠ 0 :=
  ⟨List.mem_of_find?_eq_some e,by
    unfold pivot at e
    have h := List.find?_some e
    exact of_decide_eq_true h⟩

theorem empty (e : pivot r D = none) : ∀ x ∈ D.dirs, r.read x = 0 := by
  simpa only [pivot,List.find?_eq_none,decide_eq_true_eq,ne_eq,not_not] using e

theorem step_length (e : step add r D = some E) : E.dirs.length = D.dirs.length := by
  unfold step at e
  split at e
  · cases e; simp [update]
  split at e <;> cases e
  rfl

theorem length {L : List (Row K C)} (e : run add L D = some E) :
    E.dirs.length = D.dirs.length := by
  induction L generalizing D with
  | nil => cases e; rfl
  | cons r rs ih =>
    rw [run] at e
    obtain ⟨T,h,t⟩ := Option.bind_eq_some_iff.mp e
    exact (ih t).trans (step_length add h)

end QIso.Elimination
