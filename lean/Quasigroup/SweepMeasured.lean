import Quasigroup.SweepLog

/-! Per prescribed root image there are at most n plus two color comparisons, with an early exit on a target mismatch. -/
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
variable (D : Run (Perm α) A B) (u : P.gen A = ↑H.S) (a : Ink α) (K : Stage Q)

def measured : Trace α (State (Perm α)) :=
  if v : Q.gen B = ↑K.S then
    let layers := D.allLayers P Q
    let d := layers.value.changeSets u v
    ⟨(d.tint member member_ok a).map.write (S := H.S) (T := K.S),
      layers.tries,Call.colors d a :: layers.log⟩
  else ⟨none,0,[]⟩

theorem measured_eq : (D.measured u a K).value = D.complete u a K := by
  unfold measured complete
  split
  · dsimp only
    rw [D.allLayers_eq]
  rfl

theorem measured_count (n : ℕ) (high : Fintype.card α ≤ n) :
    (D.measured u a K).tries = 0 ∧ (D.measured u a K).log.length ≤ n+2 := by
  unfold measured
  split
  · obtain ⟨v,e⟩ := D.length P Q (Nat.card α+1)
    simp only [allLayers,Trace.map,v,e,List.length_cons,Nat.card_eq_fintype_card]
    exact ⟨trivial,Nat.succ_le_succ (Nat.succ_le_succ high)⟩
  exact ⟨rfl,Nat.zero_le _⟩

theorem measured_groups (h : D.Good J) :
    ∀ c ∈ (D.measured u a K).log, Based J c.input := by
  intro c e
  unfold measured at e
  split at e
  next v =>
    rcases List.mem_cons.mp e with rfl|t
    · rw [allLayers_eq]
      exact ((h.expanded member member_ok P Q).cast u v).2
    exact D.record_groups P Q h (Nat.card α+1) c t
  exact (List.not_mem_nil e).elim

end Run

end QIso.Sweep

