import Quasigroup.LatinLookup

/-! The three roles of a Latin square are symmetric in the property of admitting a unique completion in any missing coordinate. Renaming roles preserves this property. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
abbrev Role := Fin 3
abbrev Triple (α : Type u) := Role → α
abbrev Roles := Perm Role
abbrev Labels (α : Type u) := Role → Perm α
abbrev Point (α : Type u) := Role × α

def three (x y z : α) (i : Role) := if i=0 then x else if i=1 then y else z

def move (σ : Roles) (a : Triple α) := a ∘ σ.symm

abbrev Cell (P : Table α) (a : Triple α) := P.mul (a 0) (a 1) = a 2

omit [Fintype α] [DecidableEq α]

theorem unpack (a : Triple α) : three (a 0) (a 1) (a 2) = a := by
  funext i
  fin_cases i <;> rfl

theorem any (P : Table α) (a : Triple α) (i : Role) :
    ∃! x, Cell P (Function.update a i x) := by
  fin_cases i
  · simpa [Cell,Function.update_apply] using (P.right (a 1)).existsUnique (a 2)
  · simpa [Cell,Function.update_apply] using (P.left (a 0)).existsUnique (a 2)
  simp [Cell]

theorem move_update (σ : Roles) (a : Triple α) (i : Role) (x : α) :
    move σ (Function.update a i x) = Function.update (move σ a) (σ i) x := by
  funext j
  obtain ⟨j,rfl⟩ := σ.surjective j
  simp [move,Function.update_apply]

theorem fill (P : Table α) (σ : Roles) (a : Triple α) (i : Role) :
    ∃! x, Cell P (move σ (Function.update a i x)) := by
  simp only [move_update]
  exact any P _ _

end QIso.Latin

