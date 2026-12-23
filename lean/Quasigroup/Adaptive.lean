import Quasigroup.TrialStep

/-! The adaptive doubling search. Successive iterations need only a
current group and a natural threshold. A strict move or a doubling
increases bits(U)+t by at least one. A stationary move is justified
by the score test; termination is bounded using the input order. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy.Law
variable {G Ω : Type*} [Fintype Ω] [AddCommGroup G] [Fintype G] (μ : Law Ω) (X : Ω → G)
  {A : AddSubgroup G}

abbrev State (G : Type*) [AddCommGroup G] := AddSubgroup G × ℕ

def test (L : ℕ) (s : State G) : Prop :=
  μ.step X (s.2+L) s.1 = s.1 ∧ 2*(μ.region X).score s.1 ≤ s.2

def advance (L : ℕ) (s : State G) : State G :=
  if μ.step X (s.2+L) s.1 = s.1 then
    if 2*(μ.region X).score s.1 ≤ s.2 then s else (s.1,s.2*2)
  else (μ.step X (s.2+L) s.1,s.2)

def inRange (A : AddSubgroup G) (s : State G) : Prop :=
  s.1 ≤ A ∧ 0 < s.2 ∧ (s.2:ℝ) ≤ 1+4*(μ.region X).score A

def level (s : State G) := bits s.1 + (s.2:ℝ)

theorem score_nonneg (W : AddSubgroup G) : 0 ≤ (μ.region X).score W :=
  le_trans (abs_nonneg _) (μ.order_and_labels X W).1

theorem score_cap (hA : LargestBest μ X A) :
    (μ.region X).score A ≤ Real.logb 2 (Fintype.card G) := by
  apply (hA.1 ⊥).trans
  rw [objective_eq,bits,AddSubgroup.card_bot,Nat.cast_one,Real.logb_one]
  have h : μ.ent (quotient ⊥ X) ≤ μ.ent X :=
    μ.mono (fun _ _ e => congrArg (QuotientAddGroup.mk' (⊥ : AddSubgroup G)) e)
  linarith [μ.ent_size X]

theorem start_ok (A : AddSubgroup G) : μ.inRange X A (⊥,1) := by
  refine ⟨bot_le,by simp,?_⟩
  simp only [Nat.cast_one]
  linarith [μ.score_nonneg X A]

theorem level_bound (hA : LargestBest μ X A) (s : State G) (hs : μ.inRange X A s) :
    level s ≤ 1+5*Real.logb 2 (Fintype.card G) := by
  have h := bits_cap s.1
  rw [Nat.card_eq_fintype_card] at h
  unfold level
  linarith [hs.2.2,μ.score_cap X hA]

variable {P : ℕ} [NeZero P] (hP : ∀ x : G, P • x = 0) (L : ℕ) (hL : P ≤ 2^L)
include hP hL

theorem accepts (hA : LargestBest μ X A) (s : State G) (hs : μ.inRange X A s)
    (e : μ.test X L s) : s.1 = A := by
  have h : (μ.region X).score A ≤ (μ.region X).score s.1 := hA.1 s.1
  exact (μ.step_adequate X hP L hL hA hs.1 _ hs.2.1 (by linarith [e.2])).mp e.1

theorem move (hA : LargestBest μ X A) (s : State G) (hs : μ.inRange X A s) :
    μ.inRange X A (μ.advance X L s) ∧
    (μ.test X L s ∨ 1 + level s ≤ level (μ.advance X L s)) := by
  obtain ⟨h₁,h₂⟩ := μ.step_between X hA hs.1 (s.2+L)
  rw [advance]
  split
  · rename_i e
    split
    · rename_i stop
      exact ⟨hs,Or.inl ⟨e,stop⟩⟩
    · rename_i small
      have h : (s.2:ℝ) < 2*(μ.region X).score A := by
        by_contra! hh
        have he := (μ.step_adequate X hP L hL hA hs.1 _ hs.2.1 hh).mp e
        exact small (he.symm ▸ hh)
      refine ⟨⟨hs.1,Nat.mul_pos hs.2.1 (by decide),?_⟩,Or.inr ?_⟩
      · simp only [Nat.cast_mul,Nat.cast_ofNat]
        linarith
      · simp only [level,Nat.cast_mul,Nat.cast_ofNat]
        linarith [show (1:ℝ) ≤ s.2 by exact_mod_cast hs.2.1]
  · rename_i e
    have h := bits_strict (h₁.lt_of_ne (Ne.symm e))
    refine ⟨⟨h₂,hs.2⟩,Or.inr ?_⟩
    simp only [level]
    linarith

theorem trajectory (hA : LargestBest μ X A) (i : ℕ) :
    let s := (μ.advance X L)^[i] (⊥,1)
    μ.inRange X A s ∧ (μ.test X L s ∨ (i:ℝ)+1 ≤ level s) := by
  induction i with
  | zero =>
    refine ⟨μ.start_ok X A,Or.inr ?_⟩
    simp [level,bits]
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨h₁,h₂⟩ := μ.move X hP L hL hA _ ih.1
    refine ⟨h₁,?_⟩
    rcases ih.2 with stop|growth
    · left
      rw [advance,if_pos stop.1,if_pos stop.2]
      exact stop
    · rcases h₂ with e|h
      · left
        rw [advance,if_pos e.1,if_pos e.2]
        exact e
      · right
        push_cast
        linarith

theorem finish (hA : LargestBest μ X A) (i : ℕ)
    (hi : 5*Real.logb 2 (Fintype.card G) < (i:ℝ)) :
    ((μ.advance X L)^[i] (⊥,1)).1 = A := by
  obtain ⟨ok,hh⟩ := μ.trajectory X hP L hL hA i
  exact μ.accepts X hP L hL hA _ ok
    (hh.resolve_right fun h => by linarith [μ.level_bound X hA _ ok])

theorem trials_bound (hA : LargestBest μ X A) (i : ℕ) :
    let s := (μ.advance X L)^[i] (⊥,1)
    (bounded s.1 (s.2+L)).card ≤ (Fintype.card G)^(s.2+L) ∧
      ((s.2+L : ℕ):ℝ) ≤ 1+4*(μ.region X).score A+L := by
  refine ⟨bounded_card _ _,?_⟩
  rw [Nat.cast_add]
  exact add_le_add (μ.trajectory X hP L hL hA i).1.2.2 le_rfl

end QIso.Entropy.Law
