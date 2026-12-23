import Quasigroup.HyperbolicNumbers
import Quasigroup.HyperbolicCopy

/-! Small-index stabilizers in the split elementary group. Vectors alone suffice and the field is finite but otherwise unrestricted. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}

abbrev elementaryGroup (s : Shape K) (I : Type v) [Fintype I] :=
  group s ([] : List (V I K))

theorem Stage.stabilizer (e : Stage s S) :
    elementaryGroup s I ⊓ fixed S = group s S :=
  le_antisymm e.trim (le_inf (shrink (fun _ _ => by simp [Free])) (fixes _ _))

variable [Finite K] (P : Subgroup (Aut I K)) {b : ℝ}

theorem small (p : 0 ≤ b) (r : 27000*(1+b) ≤ Fintype.card I)
    (i : Real.logb (Nat.card K) (P.relIndex (elementaryGroup s I)) ≤ b*Fintype.card I) :
    ∃ L : List (V I K), (L.length:ℝ) ≤ 13440*b+8 ∧ Stage s L ∧
      elementaryGroup s I ⊓ fixed L = group s L ∧ group s L ≤ P := by
  obtain ⟨size,h,t⟩ := numbers p r
  obtain ⟨e⟩ : Nonempty (Fin (reserve b) ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  obtain ⟨S,n,d⟩ := copy_tests P (s := s) Safe.one p size i
  obtain ⟨T,m,f⟩ := copy_tests P (twist_safe s (Set.range e)) p size i
  obtain ⟨w,z,c⟩ := t S.length T.length n m
  have k : Known s (constraints e s S T) P := two e d f (by rwa [Fintype.card_fin])
  obtain ⟨L,E,l,a,_⟩ := retained _ (by rwa [constraints_length,Fintype.card_fin]) k
  rw [constraints_length,Fintype.card_fin] at l
  exact ⟨L,(Nat.cast_le.mpr l).trans c,E,E.stabilizer,a⟩

theorem small_index (p : 0 ≤ b) (r : 27000*(1+2*b) ≤ Fintype.card I)
    (i : Real.logb (Nat.card K) (P.relIndex (elementaryGroup s I)) ≤ b*(2*Fintype.card I)) :
    ∃ L : List (V I K), (L.length:ℝ) ≤ 26880*b+8 ∧ elementaryGroup s I ⊓ fixed L ≤ P := by
  obtain ⟨L,n,_,e,h⟩ := small P (s := s) (by positivity) r (by linarith)
  exact ⟨L,by linarith,e.le.trans h⟩

end QIso.Hyperbolic

