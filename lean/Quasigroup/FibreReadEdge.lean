import Quasigroup.FibreReadGate
import Quasigroup.FibreReadReturn

/-! One comparison first transports the row index and then tests the permitted lifts in that coset. Failure in the index test is charged before returning. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open FibreArchive
variable (R : Rows D G) (J K : V.Strip a) (A : Access G n c ε)
    (cap : Nat.card (V.Strip a) ≤ NameBoard.limit n ε) (g : G) (L : List G)
    (next : ∀ s : Slice R J, Answer s.target (n+3) n c ε)

def edge : Answer (fun y => y ∈ coset g (groupOf L) ∧ R.table.edge J K y) (n+4) n c ε := by
  let q := select R.act J K A cap g L
  cases eq : q.state with
  | none =>
    refine ⟨none,Reply.rejected.mpr ?_,q.spent,q.paid.trans ?_⟩
    · rintro ⟨y,h,_,e⟩
      have t := (q.correct y).mp ⟨h,e⟩
      rw [eq] at t
      exact t
    exact le_mul_of_one_le_left (by unfold NameBoard.budget; positivity)
      (by exact_mod_cast (show 1 ≤ n+4 by omega))
  | some v =>
    obtain ⟨r,S⟩ := v
    have h : ∀ y, y ∈ coset r (groupOf S) ↔ y ∈ coset g (groupOf L) ∧ R.act y J = K := by
      intro y
      have f := q.correct y
      rw [eq] at f
      exact f.symm
    let s : Slice R J := ⟨r,S,fixed R.act J K (fun y t => ((h y).mp t).2)⟩
    let z := next s
    refine ⟨z.state,?_,z.spent+q.spent,?_⟩
    · intro y
      refine Iff.trans ?_ (z.correct y)
      change _ ∧ R.holds J y ∧ R.act y J = K ↔ y ∈ coset r (groupOf S) ∧ R.holds J y
      rw [h]
      exact ⟨fun ⟨p,a,b⟩ => ⟨⟨p,b⟩,a⟩,fun ⟨⟨p,b⟩,a⟩ => ⟨p,a,b⟩⟩
    rw [Nat.cast_add,show n+4 = (n+3)+1 from rfl,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add z.paid q.paid

end QIso.FibreRead

