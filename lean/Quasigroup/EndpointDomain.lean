import Quasigroup.MovingBase

/-! Endpoint choices may be proper subsets of the ambient group used
for encoding. They can depend both on the source vertex and on the
current base map. Restriction commutes with every refinement round. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Consistency
variable {I G A : Type*}

abbrev UniformPairs (I A : Type*) := Pairs (fun _ : I => A)

def restrict (R : UniformPairs I A) (D : I → Set A) : Pairs (fun i => ↥(D i)) :=
  fun i j a b => R i j a.val b.val

theorem commutes (R : UniformPairs I A) (D : I → Set A)
    (allowed : ∀ i j a b, R i j a b → a ∈ D i ∧ b ∈ D j)
    (n : ℕ) (i j : I) (a : D i) (b : D j) :
    stage (restrict R D) n i j a b ↔ stage R n i j a.val b.val := by
  induction n generalizing i j with
  | zero => rfl
  | succ n ih =>
    simp only [stage,refinePairs]
    rw [ih i j]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · intro h k
      obtain ⟨c,h₁,h₂⟩ := h k
      exact ⟨c.val,(ih i k a c).mp h₁,(ih k j c b).mp h₂⟩
    · intro h k
      obtain ⟨c,h₁,h₂⟩ := h k
      have hc := (allowed _ _ _ _ (stage_le R n _ _ _ _ h₁)).2
      exact ⟨⟨c,hc⟩,(ih i k _ _).mpr h₁,(ih k j _ _).mpr h₂⟩

theorem restricted_exact (R : UniformPairs I A) (D : I → Set A)
    (allowed : ∀ i j a b, R i j a b → a ∈ D i ∧ b ∈ D j)
    (N : Network (restrict R D)) (n : ℕ) (stable : stage R (n+1) = stage R n) :
    (∃ s, Satisfies R s) ↔ ∀ x, ∃ a, stage R n x x a a := by
  have fixed : stage (restrict R D) (n+1) = stage (restrict R D) n := by
    funext i j a b
    rw [commutes R D allowed,commutes R D allowed,stable]
  refine ⟨?_,?_⟩
  · rintro ⟨s,h⟩ x
    exact ⟨_,survives h n x x⟩
  · intro h
    have hh (x : I) : ∃ a, stage (restrict R D) n x x a a := by
      obtain ⟨a,ha⟩ := h x
      have hx := (allowed _ _ _ _ (stage_le R n _ _ _ _ ha)).1
      exact ⟨⟨a,hx⟩,(commutes R D allowed n _ _ _ _).mpr ha⟩
    obtain ⟨s,hs⟩ := (N.solved n fixed).mpr hh
    exact ⟨fun x => (s x).val,hs⟩

variable [Group G] [Group A] [MulAction G I] [Fintype I] [Fintype G] [Fintype A]

theorem Compatible.allowed_diagonal {R : Family I G A} (h : Compatible R)
    (D : G → I → Set A)
    (allowed : ∀ g i j a b, R g i j a b → a ∈ D g i ∧ b ∈ D g j)
    (N : ∀ g, Network (restrict (R g) (D g))) :
    ∃ n ≤ (Fintype.card I)^4 *
        (Nat.log 2 (Fintype.card G * (Fintype.card A)^2)+1),
      ∀ g, (∃ s, Satisfies (R g) s) ↔ ∀ x, ∃ a, stage (R g) n x x a a := by
  obtain ⟨n,hb,he⟩ := h.rounds
  exact ⟨n,hb,fun g => restricted_exact _ _ (allowed g) (N g) n (he g)⟩

end QIso.Consistency
