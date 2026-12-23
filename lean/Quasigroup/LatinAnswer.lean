import Quasigroup.LatinMenu

/-! Merge all returned cosets and remove redundant generators on a base of 3n tagged points. Emptiness rejects precisely the absence of every allowed relabeling. -/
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

def tags (d : Miller.Order α) : List (Point α) := List.finRange 3 ×ˢ d.list

omit [Fintype α] [DecidableEq α] in
theorem tags_full (d : Miller.Order α) (x : Point α) : x ∈ tags d :=
  List.mem_product.mpr ⟨List.mem_finRange _,d.full _⟩

def raw := Records.join (m.children d P Q a C)

def answer := Soluble.shrink (Sims.member (tags d) (tags d).length) (m.raw d P Q a C)

theorem exact_answer : (m.goal P Q).Matches (m.answer d P Q a C) := by
  apply (Records.matches_iff _ _).mpr
  have e := Records.union_correct (m.goal P Q) (m.children d P Q a C) (m.union d P Q a C)
  exact fun g => (e g).trans (Soluble.shrink_eq (Sims.faithful (tags_full d))
    (m.raw d P Q a C) g).symm

theorem decisions :
    m.answer d P Q a C = none ↔ ¬∃ σ, m.accepts σ ∧ ∃ p, Valid P Q σ p := by
  have v := m.exact_answer d P Q a C
  cases e : m.answer d P Q a C with
  | none =>
    rw [e] at v
    refine iff_of_true rfl ?_
    rintro ⟨σ,u,p,t⟩
    exact v ⟨_,σ,u,p,t,rfl⟩
  | some z =>
    rw [e] at v
    obtain ⟨σ,u,p,t,_⟩ := (show m.Rel P Q z.1 from v.1)
    exact iff_of_false (by simp) (fun h => h ⟨σ,u,p,t⟩)

variable {r : Perm (Point α)} {L : List (Perm (Point α))}

theorem emits (h : m.answer d P Q a C = some (r,L)) :
    m.Rel P Q r ∧ groupOf L = m.aut P ∧
    (∀ f, m.Rel P Q f ↔ f ∈ coset r (groupOf L)) ∧ 2^L.length ≤ Nat.card (m.aut P) := by
  have v := m.exact_answer d P Q a C
  rw [h] at v
  refine ⟨v.1,v.2,(Records.matches_iff _ _).mp v,?_⟩
  rw [← show groupOf L = m.aut P from v.2]
  unfold answer at h
  cases w : m.raw d P Q a C with
  | none => rw [w] at h; cases h
  | some u =>
    rw [w] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact Short.short (Sims.faithful (tags_full d)) _

end Mode

end QIso.Latin

