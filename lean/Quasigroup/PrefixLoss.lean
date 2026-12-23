import Quasigroup.PrefixWitness

/-! A uniform estimate for trials that fail independence. Counts are
kept integral throughout, including the length-zero case. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Prefix
open Finset
universe v
variable {A : Type v} [Fintype A] [DecidableEq A] {C u l k K : ℕ}
    {f : List A → Prop} {p : List A} {R : Rank A} {S : Finset A}

section
variable {X : Type*} [Fintype X] {r t b : X → Prop}

theorem tally_cap (r : X → Prop) : tally r ≤ Fintype.card X := by
  unfold tally
  exact (card_le_card (filter_subset _ _)).trans_eq card_univ

theorem tally_mono (inc : ∀ x, r x → t x) : tally r ≤ tally t :=
  card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,inc x (mem_filter.mp hx).2⟩)

theorem tally_split (inc : ∀ x, r x → t x ∨ b x) : tally r ≤ tally t + tally b := by
  unfold tally
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  rcases inc x (mem_filter.mp hx).2 with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
end

def lost (R : Rank A) (S : Finset A) (k : ℕ) :=
  tally fun t : Fin k → A => ¬R.Adds S (List.ofFn t)

theorem bad (small : ∀ T : Finset A, T.card < S.card + k →
    tally (R.Has T) ≤ K) :
    Fintype.card A * lost R S k ≤ k*K*Fintype.card A^k := by
  induction k generalizing S with
  | zero => simp [lost,tally]
  | succ k ih =>
    let m := Fintype.card A
    let b (x : A) := tally (fun t : Fin k → A => ¬R.Adds S (x::List.ofFn t))
    have step (x : A) : m * b x ≤ (if R.Has S x then m^(k+1) else 0) + k*K*m^k := by
      by_cases e : R.Has S x
      · rw [if_pos e,pow_succ']
        apply le_add_right
        apply Nat.mul_le_mul_left
        have h : b x ≤ Fintype.card (Fin k → A) := tally_cap _
        simpa [Fintype.card_fun,m] using h
      rw [if_neg e,zero_add]
      have h : b x ≤ lost R (insert x S) k := by
        apply tally_mono
        intro t ht good
        have one := Rank.adds_one.mpr e
        have g : R.Adds ([x].toFinset ∪ S) (List.ofFn t) := by simpa using good
        exact ht (one.merge g).swap
      exact (Nat.mul_le_mul_left _ h).trans (ih (fun T ht => small T (by
        have := card_insert_le x S
        omega)))
    have eq : lost R S (k+1) = ∑ x, b x := by
      rw [lost,slice]
      simp only [List.ofFn_cons,b]
    have count := small S (by omega)
    rw [eq,mul_sum]
    refine (sum_le_sum (fun i _ => step i)).trans ?_
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,Nat.cast_id,card_univ]
    calc
      _ ≤ K*m^(k+1) + m*(k*K*m^k) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ count) _
      _ = (k+1)*K*Fintype.card A^(k+1) := by unfold m; ring

def remaining (R : Rank A) (S : Finset A) (f : List A → Prop) (p : List A) (k : ℕ) :=
  tally (fun t : Fin k → A => f ((List.ofFn t).reverse ++ p) ∧ R.Adds S (List.ofFn t))

theorem split (R : Rank A) (S : Finset A) (f : List A → Prop) (p : List A) (k : ℕ) :
    count f p k ≤ remaining R S f p k + lost R S k := by
  apply tally_split
  intro x hx
  by_cases h : R.Adds S (List.ofFn x)
  · exact Or.inl ⟨hx,h⟩
  · exact Or.inr h

theorem half {a d g t b m H : ℕ} (hm : 0 < m) (density : a ≤ d*t)
    (split : t ≤ g+b) (bad : m*b ≤ H*a) (room : 2*d*H ≤ m) : a ≤ 2*d*g := by
  have le : m*(2*d*b) ≤ m*a := by
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ bad).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ room)
  have hb := Nat.le_of_mul_le_mul_left le hm
  have upper := (Nat.mul_le_mul_left 2 density).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d split))
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc] at upper
  omega

theorem many (h : live C u f k p) (small : ∀ T : Finset A, T.card < S.card + k →
    tally (R.Has T) ≤ K) (hm : 0 < Fintype.card A)
    (room : 2*C^(price (u+p.length) k)*(k*K) ≤ Fintype.card A) :
    Fintype.card A^k ≤ 2*C^(price (u+p.length) k) * remaining R S f p k :=
  half hm (density h) (split R S f p k) (bad small) room

end QIso.Geometry.Prefix
