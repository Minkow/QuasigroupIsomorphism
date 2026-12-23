import Quasigroup.LatinOrigins

/-! Lifting with variable target origins is affine on the group of symbol permutations. Its linear part uses only the source coordinates. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a b : α × α) (s : Perm α)

def land (p : Labels α) := (p 0 a.1,p 1 a.2)

omit [Fintype α] in
theorem recover (p : Labels α) (u : P.Isotopy Q (p 0) (p 1) (p 2)) :
    (normalized d P a).Iso (normalized d Q (land a p)) (p 2) ∧
      extend d P Q a (land a p) (p 2) = p := by
  rw [normalized_eq,normalized_eq]
  refine ⟨P.iso_of_isotopy Q u a.1 a.2,?_⟩
  obtain ⟨x,y⟩ := P.lifts_unique Q u a.1 a.2
  funext i
  fin_cases i
  · exact (row d P Q a (land a p) (p 2)).trans x
  · exact (column d P Q a (land a p) (p 2)).trans y
  exact symbol d P Q a _ _

def slope : Perm α →* Perm (Point α) where
  toFun g := act 1 (extend d P P a a g)
  map_one' := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    simp [act_apply,extend]
  map_mul' g h := by
    apply Equiv.ext
    rintro ⟨i,x⟩
    simp [act_apply,extend]

def origin (σ : Roles) : Perm (Point α) := act σ (extend d P Q a b 1)

omit [Fintype α] in
theorem lift_eq (σ : Roles) :
    origin d P Q a b σ * slope d P a s = act σ (extend d P Q a b s) := by
  apply Equiv.ext
  rintro ⟨i,x⟩
  change (act σ (extend d P Q a b 1) * act 1 (extend d P P a a s)) (i,x) = _
  simp [act_apply,extend]

end QIso.Latin

