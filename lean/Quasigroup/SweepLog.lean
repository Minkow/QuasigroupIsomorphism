import Quasigroup.SweepTrace

/-! Record the actual comparison input at each multiplication layer. Forgetting the log gives the same materialized action, including its representative and its chosen generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
variable {J : Type t} [Group J] {n : ℕ}
namespace Run
variable (D : Run (Perm α) A B) (P Q : Table α)

def record : (i : ℕ) → Trace α (Run (Perm α) (layer P A i) (layer Q B i))
  | 0 => ⟨D,0,[]⟩
  | i+1 =>
    let v := record i
    ⟨(v.value.step P Q member member_ok).reset,v.tries,Call.equality v.value P Q :: v.log⟩

theorem record_eq (i : ℕ) :
    (D.record P Q i).value = D.build P Q member member_ok i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [record,build]; simp only [ih]

theorem length (i : ℕ) :
    (D.record P Q i).tries = 0 ∧ (D.record P Q i).log.length = i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => simp [record,ih.1,ih.2]

theorem record_groups (h : D.Good J) (i : ℕ) :
    ∀ c ∈ (D.record P Q i).log, Based J c.input := by
  induction i with
  | zero => exact fun _ e => (List.not_mem_nil e).elim
  | succ i ih =>
    intro c e
    rw [record] at e
    rcases List.mem_cons.mp e with rfl|t
    · rw [record_eq]
      exact (h.build member member_ok P Q i).2
    exact ih _ t

def allLayers :=
  (D.record P Q (Nat.card α+1)).map (fun d => d.changeSets
    (stationary P _ (Nat.le_succ _)) (stationary Q _ (Nat.le_succ _)))

theorem allLayers_eq :
    (D.allLayers P Q).value = D.expanded P Q member member_ok := by
  simp only [allLayers,Trace.map,record_eq,expanded]

end Run

end QIso.Sweep

