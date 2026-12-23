import Quasigroup.LatinAnswer

/-! The image of the unit of the source loop is already determined by the target pair of origins. Only the remaining generating points need to be encoded. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {P Q R : Table α} {n : ℕ}
variable {σ τ : Roles} {p q : Labels α} {a : Triple α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)

variable {J : Finset α} (full : (normalized d P a).generated ({P.mul a.1 a.2} ∪ J) = univ)

include full in
theorem determines (u : Valid P Q σ p) (v : Valid P Q σ q) (e : land a p = land a q)
    (agree : ∀ x ∈ J, p 2 x = q 2 x) : p = q := by
  let T := rotate d Q σ
  have i := (parastrophe d P Q σ p).mp u
  have j := (parastrophe d P Q σ q).mp v
  obtain ⟨s,r⟩ := recover d P T a p i
  obtain ⟨t,w⟩ := recover d P T a q j
  rw [e] at s r
  have root : p 2 (P.mul a.1 a.2) = q 2 (P.mul a.1 a.2) := by
    rw [i,j]
    exact congrArg (fun b => T.mul b.1 b.2) e
  let M := normalized d P a
  let X := {x | p 2 x = q 2 x}
  have c : M.Closed X := by
    intro x y m h
    change p 2 (M.mul x y) = q 2 (M.mul x y)
    rw [s,t]
    exact congrArg₂ _ m h
  have eq : p 2 = q 2 := by
    apply Equiv.ext
    intro x
    have known : (↑({P.mul a.1 a.2} ∪ J) : Set α) ⊆ X := by
      intro y hy
      rcases mem_union.mp hy with h|h
      · exact (mem_singleton.mp h).symm ▸ root
      exact agree _ h
    apply M.gen_le c known
    rw [← Table.in_generated,full]
    exact mem_univ _
  rw [eq] at r
  exact r.symm.trans w

end QIso.Latin

