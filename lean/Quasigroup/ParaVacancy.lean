import Quasigroup.ParaRule

/-! A spare source outside the two endpoints and the two observed
indices converts invariance of a reading into vanishing. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

variable {s : Shape K} {U : Type w} [AddCommGroup U]
    {T : I → I → K → U → U} {F : Matrix I I K → U}

variable [Fintype I]

omit [DecidableEq I] in
theorem vacant (large : 5 ≤ Fintype.card I) (i j k l : I) :
    ∃ a : I, a ≠ i ∧ a ≠ j ∧ a ≠ k ∧ a ≠ l := by
  classical
  have h : ({i,j,k,l} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    have e : ({i,j,k,l} : Finset I).card ≤ 4 :=
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_insert_le ..).trans
        (Nat.succ_le_succ ((Finset.card_insert_le ..).trans (by simp)))))
    exact lt_of_le_of_lt e large
  obtain ⟨a,_,t⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨a,by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using t⟩

namespace Rule
variable (h : Rule s T F)
include h

theorem expand (large : 5 ≤ Fintype.card I)
    (zero : ∀ k i t, T k i t 0 = 0)
    (off : ∀ i j, i ≠ j → ∀ z, F (s.pair i j z) = 0)
    (X : Matrix I I K) (m : s.Good X) : F X = 0 := by
  have g : Rule s T (fun _ => 0) :=
    ⟨fun _ _ _ _ => (zero_add _).symm,fun _ _ _ _ _ _ _ => (zero _ _ _).symm⟩
  exact h.agree g (fun i => (vacant large i i i i).elim fun a t => ⟨a,t.1⟩) off X m

theorem vanish (large : 5 ≤ Fintype.card I) (k j r c : I)
    {A : Type r} [AddCommGroup A] (ev : U →+ A)
    (free : ∀ i, i ≠ r → i ≠ c → ∀ v, ev (T k i 1 v) = ev v)
    (z : K) : ev (F (s.pair k j z)) = 0 := by
  obtain ⟨i,a,b,d,e⟩ := vacant large k j r c
  exact h.read b a.symm ev (free i d e) z

end Rule

end QIso.Parabolic
