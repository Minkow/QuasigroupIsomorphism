import Quasigroup.LatinFamily

/-! A finite implementation of the principal isotope and its three coordinate maps. A single source origin suffices for all target guesses. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a b : α × α) (s : Perm α)

def coordinates : Labels α := three (right d P a.2) (left d P a.1) 1

def normalized : Table α where
  mul x y := P.mul ((right d P a.2).symm x) ((left d P a.1).symm y)
  left _ := (P.left _).comp (left d P a.1).symm.bijective
  right _ := (P.right _).comp (right d P a.2).symm.bijective

def extend : Labels α :=
  fun i => (coordinates d Q b i)⁻¹*s*coordinates d P a i

omit [Fintype α]
omit [DecidableEq α] in
theorem table_ext {P Q : Table α} (e : P.mul = Q.mul) : P = Q := by
  cases P
  cases Q
  congr

theorem normalized_eq : normalized d P a = P.loop a.1 a.2 := by
  apply table_ext
  funext x y
  change P.mul ((right d P a.2).symm x) ((left d P a.1).symm y) = _
  rw [right_eq,left_eq]
  rfl

theorem row : extend d P Q a b s 0 = P.rowLift Q a.2 b.2 s := by
  change (right d Q b.2)⁻¹*s*right d P a.2 = _
  rw [right_eq,right_eq]
  exact Equiv.ext (fun _ => rfl)

theorem column : extend d P Q a b s 1 = P.colLift Q a.1 b.1 s := by
  change (left d Q b.1)⁻¹*s*left d P a.1 = _
  rw [left_eq,left_eq]
  exact Equiv.ext (fun _ => rfl)

theorem symbol : extend d P Q a b s 2 = s := Equiv.ext (fun _ => rfl)

theorem extends_iso (u : (normalized d P a).Iso (normalized d Q b) s) :
    let p := extend d P Q a b s
    P.Isotopy Q (p 0) (p 1) (p 2) ∧ p 0 a.1 = b.1 ∧ p 1 a.2 = b.2 := by
  rw [normalized_eq,normalized_eq] at u
  simp only [row,column,symbol]
  exact P.isotopy_of_iso Q u

end QIso.Latin

