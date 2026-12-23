import Quasigroup.LatinProvider

/-! Use precisely one query per target pair of origins and permitted change of roles. Each query returns one right coset in the full tagged permutation group. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)
namespace Mode
variable (m : Mode) (C : Provider α)

def roles : Mode → List Roles
  | .isotopy => [1]
  | .mainClass => Table.candidates 3

theorem member (σ : Roles) : σ ∈ m.roles ↔ m.accepts σ := by
  cases m
  · exact List.mem_singleton
  exact iff_of_true (Table.candidate σ) trivial

def options : Mode → ℕ
  | .isotopy => 1
  | .mainClass => 6

theorem count : m.roles.length = m.options := by
  cases m
  · rfl
  exact (Table.candidates_length 3).trans (by decide)

def menu : List (Entry α) := m.roles ×ˢ (d.list ×ˢ d.list)

omit [Fintype α] [DecidableEq α] in
theorem mem_menu (e : Entry α) : e ∈ m.menu d ↔ m.accepts e.1 := by
  obtain ⟨σ,i,j⟩ := e
  simp [menu,member,d.full]

omit [DecidableEq α] in
theorem length : (m.menu d).length = m.options*(Fintype.card α)^2 := by
  rw [menu,List.length_product,List.length_product,m.count,d.length,pow_two]

def children : List (State (Perm (Point α))) :=
  (m.menu d).map (projected d P Q a C)

omit [Fintype α] in
theorem union (f : Perm (Point α)) :
    m.Rel P Q f ↔ ∃ v ∈ m.children d P Q a C, (reply v).denotes f := by
  constructor
  · rintro ⟨σ,u,p,h,rfl⟩
    have t := (parastrophe d P Q σ p).mp h
    obtain ⟨i,j⟩ := recover d P (rotate d Q σ) a p t
    let e := (σ,land a p)
    refine ⟨_,List.mem_map_of_mem ((m.mem_menu d e).mpr u),
      (projected_iff d P Q a C e _).mpr ⟨p 2,i,?_⟩⟩
    exact congrArg (act σ) j
  rintro ⟨v,i,h⟩
  obtain ⟨e,j,rfl⟩ := List.mem_map.mp i
  obtain ⟨s,t,u⟩ := (projected_iff d P Q a C e f).mp h
  exact ⟨e.1,(m.mem_menu d e).mp j,_,(parastrophe d P Q e.1 _).mpr
    (extends_iso d P (rotate d Q e.1) a e.2 s t).1,u⟩

end Mode

end QIso.Latin

