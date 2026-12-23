import Quasigroup.WordTable

/-! Computing the doubling parameter from actual words, including
the empty word. The cardinality comparison is invariant under changes
of the labels used to store the equality classes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy
variable {A B C : Type*} {p s : ℕ} {R : Rules A s}

theorem equal_count {f : A → B} {g : A → C}
    (h : ∀ i j, f i = f j ↔ g i = g j) : logValues f = logValues g := by
  have key : (Set.range f).ncard = (Set.range g).ncard := by
    apply Set.ncard_congr (fun _ ha => g (Classical.choose ha))
    · exact fun _ _ => Set.mem_range_self _
    · intro a b ha hb e
      exact (Classical.choose_spec ha).symm.trans (((h _ _).mpr e).trans (Classical.choose_spec hb))
    · rintro _ ⟨i,rfl⟩
      have hi : f i ∈ Set.range f := Set.mem_range_self _
      exact ⟨f i,hi,(h _ _).mp (Classical.choose_spec hi)⟩
  change Real.logb 2 ((Set.range f).ncard:ℝ) = Real.logb 2 ((Set.range g).ncard:ℝ)
  rw [key]

def Rules.values (R : Rules A s) (r : ℕ) :=
  R.value '' {w | w.card ≤ r}

def Rules.pair (R : Rules A s) (x : A × A) := R.value ({x.1} + {x.2})

def Rules.gap [Fintype A] (R : Rules A s) :=
  Real.logb 2 (R.values 2).ncard - Real.logb 2 (Fintype.card A)

namespace Alphabet
variable (F : Alphabet R p) [Nonempty A]

include F in
theorem pairs (hs : 2 ≤ s) : Set.range R.pair = R.values 2 := by
  let z := F.mul 0 (Classical.arbitrary A)
  have hz : R.same {z} 0 := F.zero _
  have he (a : A) : R.pair (a,z) = R.value {a} := by
    apply (R.equal (by simp; omega) (by simp; omega)).mpr
    have e := R.add (x := {a}) (y := {a}) (by simp; omega)
      (by simp; omega) (R.refl _ (by simp; omega)) hz
    simpa only [add_zero] using e
  ext k
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨{a}+{b},by simp,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    change w.card ≤ 2 at hw
    interval_cases h : w.card
    · rw [Multiset.card_eq_zero.mp h]
      exact ⟨(z,z),(he z).trans ((R.equal (by simp; omega) (by simp)).mpr hz)⟩
    · obtain ⟨a,rfl⟩ := Multiset.card_eq_one.mp h
      exact ⟨(a,z),he a⟩
    · obtain ⟨a,b,rfl⟩ := Multiset.card_eq_two.mp h
      exact ⟨(a,b),by simp [Rules.pair,Multiset.singleton_add]⟩

variable [Fintype A] [Fact p.Prime]

omit [Nonempty A] in
theorem pair_eq (hs : 2 ≤ s) (a b : A × A) :
    F.window.see (Law.plus (unit p) (unit p)) a =
      F.window.see (Law.plus (unit p) (unit p)) b ↔ R.pair a = R.pair b := by
  have h (a : A × A) : ({a.1} + {a.2} : Multiset A).card ≤ s := by simp; omega
  have e := (F.faithful (h a) (h b)).trans (R.equal (h a) (h b)).symm
  simp only [form_add,form_letter] at e
  exact e

theorem gap (hs : 2 ≤ s) : F.window.deficit (unit p) = R.gap := by
  unfold Window.deficit Rules.gap
  rw [equal_count (F.pair_eq hs),logValues,F.pairs hs]
  rfl

omit [Nonempty A] in
theorem ample (fit : 2^60 * Window.budget p R.gap ≤ s) :
    6 ≤ Window.limit p R.gap ∧ 8*Window.limit p R.gap ≤ s := by
  refine ⟨Window.limit_lb (Fact.out (p := p.Prime)).two_le _,?_⟩
  unfold Window.limit
  omega

end Alphabet
end QIso.Words
