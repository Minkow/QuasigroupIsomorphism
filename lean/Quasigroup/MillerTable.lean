import Quasigroup.MillerNodes

/-! The generator algorithm on indexed input tables. Membership can be decided from the returned record without invoking the search again. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}

variable (P Q : Table (Fin n))

def solve := (standard n).solve P Q

def recognizes (v : State (Perm (Fin n))) (f : Perm (Fin n)) :=
  match v with
  | none => false
  | some (r,L) => Sims.member (List.finRange n) n (r⁻¹*f) L

theorem recognizes_iff (v : State (Perm (Fin n))) (f : Perm (Fin n)) :
    recognizes v f = true ↔ (reply v).denotes f := by
  cases v with
  | none => simp [recognizes,reply,Reply.denotes]
  | some a =>
    obtain ⟨r,L⟩ := a
    have m := Sims.faithful (List.mem_finRange (n := n)) (r⁻¹*f) L
    rw [List.length_finRange] at m
    exact m

theorem member (f : Perm (Fin n)) : recognizes (solve P Q).state f = true ↔ P.Iso Q f :=
  (recognizes_iff _ _).trans
    (((Records.matches_iff _ _).mp ((standard n).exact_solve P Q)) f).symm

theorem reference (f : Perm (Fin n)) :
    recognizes (solve P Q).state f = true ↔ f ∈ P.solutions Q := by
  rw [member,Table.solution_iff]

theorem rejects : (solve P Q).state = none ↔ ¬ ∃ f, P.Iso Q f :=
  (standard n).decision P Q

theorem specification [NeZero n] :
    let z := solve P Q
    (z.state = none ↔ ¬ ∃ f, P.Iso Q f) ∧
    (∀ r L, z.state = some (r,L) →
      P.Iso Q r ∧ groupOf L = P.aut ∧
      (∀ f, P.Iso Q f ↔ f ∈ coset r (groupOf L)) ∧
      L.length ≤ (n.log2+1)*(n.log2+2)) ∧
    z.leaves ≤ n^(n.log2+1) ∧ z.nodes ≤ (n+1)*n^(n.log2+1) := by
  refine ⟨rejects P Q,?_,?_⟩
  · intro r L h
    simpa only [Fintype.card_fin] using (standard n).answer P Q h
  have h := (standard n).budget P Q
  rw [Fintype.card_fin] at h
  exact h

end QIso.Miller

