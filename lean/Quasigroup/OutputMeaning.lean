import Quasigroup.OutputTask

/-! A specification directly on the exported arrays. A nonempty answer encodes a representative and the entire source group. An empty answer excludes all witnesses. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))

def Describes (F : Goal (Perm α)) (l : ℕ) : Data → Prop
  | none => ¬∃ g, F.accepts g
  | some (u,V) => ∃ (r : Perm α) (L : List (Perm α)),
    images e r = u ∧ L.map (images e) = V ∧ F.accepts r ∧ groupOf L = F.source ∧
    (∀ g, F.accepts g ↔ g ∈ coset r (groupOf L)) ∧ L.length ≤ l

theorem display {F : Goal (Perm α)} {s : State (Perm α)} {l : ℕ}
    (ok : F.Matches s) (b : ∀ r L, s = some (r,L) → L.length ≤ l) :
    Describes e F l (record e s) := by
  cases s with
  | none => exact ok
  | some v =>
    obtain ⟨r,L⟩ := v
    exact ⟨r,L,rfl,rfl,ok.1,ok.2,(Records.matches_iff _ _).mp ok,b _ _ rfl⟩

def Correct (s : Result) : Task → Prop
  | .iso =>
    s.order = n ∧ s.degree = n ∧ s.calls = 1 ∧
    (∃ t l, s.counts = some (t,l) ∧ t ≤ (n+1)*n^(n.log2+1) ∧ l ≤ n^(n.log2+1)) ∧
    Describes (Equiv.refl _) (Stack.target P Q) (Mode.childLimit n) s.data
  | .latin m =>
    s.order = n ∧ s.degree = 3*n ∧ s.calls = m.calls n ∧ s.counts = none ∧
    Describes (Mode.tagged n) (m.goal P Q) (Mode.finalLimit n) s.data

theorem correct [NeZero n] (k : Task) : Correct P Q (run P Q k) k := by
  cases k with
  | iso =>
    rw [run,Miller.Buffered.solve_eq]
    have u := Miller.specification P Q
    exact ⟨rfl,rfl,rfl,⟨_,_,rfl,u.2.2.2,u.2.2.1⟩,display _
      ((Miller.standard n).exact_solve P Q) (fun r L e => (u.2.1 r L e).2.2.2)⟩
  | latin m =>
    have i : (m.goal P Q).Matches (m.run P Q) := by
      rw [Mode.run,Mode.solve_eq]
      exact m.exact_answer _ _ _ _ _
    exact ⟨rfl,rfl,rfl,rfl,display _ i (fun r L e => ((m.run_spec P Q).2.1 r L e).2.2.2)⟩

theorem sound {D E : Grid} {k : Task} {r : Result} (u : solve k D E = .ok r) :
    0 < D.size ∧ ∃ R S : Table (Fin D.size),
      grid R = D ∧ grid S = E ∧ Correct R S r k := by
  obtain ⟨i,R,S,h,e,rfl⟩ := accepted u
  exact ⟨NeZero.pos _,R,S,h,e,correct R S k⟩

theorem complete [NeZero n] (k : Task) :
    ∃ r, solve k (grid P) (grid Q) = .ok r ∧ Correct P Q r k :=
  ⟨_,roundtrip P Q k,correct P Q k⟩

end QIso.Output

