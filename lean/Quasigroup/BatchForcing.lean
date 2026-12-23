import Quasigroup.PointExit
import Quasigroup.Stage

/-! Final classes as actual batches. The local forcing statement
only mentions the named input and output classes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue
open Finset
universe u v w t a b c
variable {α : Type u} {β : Type v} {γ : Type w} {ι : Type t} {κ : Type a}
    {P : Table α} {Q : Table β} {R : Table γ}

open Geometry
variable [Fintype α] {E : Setoid α}

structure Family (P : Table α) where
  H : Stage P
  E : Setoid α
  root : Permanent ↑H.S E
  uniform : Regular P ↑H.S E

namespace Family
variable (V : Family P)

def form (H : Stage P) (E : Setoid α) (p : Permanent ↑H.S E) : Family P :=
  ⟨H,final P ↑H.S E,p.round P _,final_regular _ _ _⟩

abbrev Names := Quotient V.E
abbrev label : α → V.Names := Quotient.mk V.E
def zero := V.label V.H.present.choose
def active := univ.erase V.zero

omit [Fintype α] in
theorem eq_name (x y : α) : V.label x = V.label y ↔ V.E x y :=
  ⟨Quotient.exact,Quotient.sound (s := V.E)⟩

omit [Fintype α] in
theorem at_zero (x : α) : V.label x = V.zero ↔ x ∈ V.H.S := by
  rw [eq_comm,zero,V.eq_name]
  exact V.root _ V.H.present.choose_spec _

theorem live (x : α) : V.label x ∈ V.active ↔ x ∉ V.H.S := by
  simp [active,V.at_zero]

def batches : Batches α V.Names :=
  ⟨↑V.H.S,V.label,V.active,fun x => or_iff_not_imp_left.mpr (V.live x).mpr⟩

abbrev row (T : Finset V.Names) := scope ↑V.H.S V.label T

omit [Fintype α] in
theorem old (T : Finset V.Names) : (↑V.H.S : Set α) ⊆ V.row T := fun _ hx => Or.inl hx

omit [Fintype α] in
theorem full (T : Finset V.Names) : Full V.E (V.row T) :=
  V.root.full.scope T

def implies (D : Finset V.Names) (i : V.Names) :=
  ∀ x, V.label x = i → x ∈ P.gen (V.row D)

theorem determines {D : Finset V.Names} {x : α} (e : x ∈ P.gen (V.row D)) :
    V.implies D (V.label x) := fun y hy =>
  V.uniform.saturated V.root (V.old D) (V.full D) x e ((V.eq_name x y).mp hy.symm)

theorem operation (op : Slot) (a b : α) (D : Finset V.Names) (ha : a ∈ V.row D) (hb : b ∈ V.row D) :
    V.implies D (V.label (Slot.eval P op a b)) :=
  V.determines (Slot.inside (P.gen_closed _) op (P.seed _ ha) (P.seed _ hb))

omit [Fintype α] in
theorem row_forces {D J : Finset V.Names} {i : V.Names} (le : D ⊆ J) (h : V.implies D i)
    {T : Set β} {f g : α → β} (hf : RowMap P Q (V.row J) T f) (hg : RowMap P Q (V.row J) T g)
    (agree : Set.EqOn f g (V.row D)) :
    ∀ x, V.label x = i → f x = g x :=
  fun x hx => forced hf hg (scope_mono le) agree (h x hx)

end Family
end QIso.Glue
