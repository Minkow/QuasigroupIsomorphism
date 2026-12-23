import Quasigroup.RebuiltOrder

/-! Compress the merged state by the packed sift. The output includes every automorphism of the source, with a short generating list, or the empty state exactly on negative inputs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Stack Geometry Agenda Equiv Follow KnownBoard PrimeCuts
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (P Q : Table (Fin n))
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000

theorem answer_eq :
    answer law w P Q = compact (List.finRange n) (raw law w P Q) := by
  rw [answer,Sims.Cache.finish_eq _ (U := List.finRange n) (fun _ => List.mem_finRange _)]
  cases raw law w P Q <;> rfl

theorem answer_exact : (Stack.target P Q).Matches (answer law w P Q) := by
  rw [answer_eq]
  exact compact_correct (fun _ => List.mem_finRange _) (priced law w P Q).1

theorem rejects : answer law w P Q = none ↔ ¬ ∃ g, P.Iso Q g := by
  have p := answer_exact law w P Q
  cases q : answer law w P Q with
  | none =>
    rw [q] at p
    exact iff_of_true rfl p
  | some t =>
    rw [q] at p
    exact iff_of_false (by simp) (not_not.mpr ⟨t.1,p.1⟩)

theorem short_output {r : Equiv.Perm (Fin n)} {L : List (Equiv.Perm (Fin n))}
    (e : answer law w P Q = some (r,L)) :
    P.Iso Q r ∧ Short.groupOf L = P.aut ∧ L.length ≤ Latin.Mode.childLimit n := by
  haveI : Nonempty (Fin n) := ⟨Follow.root w.core.ready⟩
  rw [answer_eq] at e
  exact compact_answer (fun _ => List.mem_finRange _) (priced law w P Q).1
    ((Fintype.card_fin n).le.trans Nat.lt_log2_self.le) e

theorem sifts_bound :
    sifts law w P Q ≤ (search law w P Q).nodes*Tally.individual n := by
  apply Tally.tests_limit _ _ (Tally.positive _) _ (fun _ _ h => (short_output law w P Q h).2.2)
  intro r L e
  exact combined_length law w (Tally.standard w.core.ready) (Follow.reference P Q)
    (Follow.root w.core.ready) coeff e

end QIso.Rebuilt

