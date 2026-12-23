import Quasigroup.LatinLength

/-! Both decisions, stated directly for the ternary graph and for the usual three permutations. The membership procedure consults only the returned record. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α]
  {n : ℕ}
variable {σ τ : Roles} {p q : Labels α}
  {g h : Perm (Point α)} (d : Miller.Order α)
variable (P Q : Table α) (a : α × α)
namespace Mode
variable (m : Mode) (C : Provider α)

theorem isotopy_iff : isotopy.answer d P Q a C = none ↔
    ¬ ∃ r b s, P.Isotopy Q r b s := by
  rw [decisions]
  apply not_congr
  constructor
  · rintro ⟨σ,e,p,h⟩
    change σ = 1 at e
    subst σ
    exact ⟨_,_,_,(valid_iff P Q p).mp h⟩
  rintro ⟨r,b,s,h⟩
  exact ⟨1,rfl,three r b s,(valid_iff P Q _).mpr h⟩

theorem mainClass_iff : mainClass.answer d P Q a C = none ↔
    ¬ ∃ σ p, Valid P Q σ p := by
  simp only [decisions,accepts,true_and]

def recognizes (v : State (Perm (Point α))) (f : Perm (Point α)) : Bool :=
  match v with
  | none => false
  | some (r,L) => Sims.member (tags d) (tags d).length (r⁻¹*f) L

theorem recognizes_iff (v : State (Perm (Point α))) (f : Perm (Point α)) :
    recognizes d v f = true ↔ (reply v).denotes f := by
  cases v with
  | none => simp [recognizes,reply,Reply.denotes]
  | some a => exact Sims.faithful (tags_full d) (a.1⁻¹*f) a.2

theorem membership (f : Perm (Point α)) :
    recognizes d (m.answer d P Q a C) f = true ↔ m.Rel P Q f :=
  (recognizes_iff _ _ _).trans (((Records.matches_iff _ _).mp
    (m.exact_answer d P Q a C)) f).symm

end Mode

end QIso.Latin

