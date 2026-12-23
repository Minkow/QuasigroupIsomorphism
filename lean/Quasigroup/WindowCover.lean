import Quasigroup.WindowSelector

/-!
# Restriction to order at most the alphabet size

A maximal subgroup below the order cap either exhausts the space or
misses the target by at most one generator. Regeneration preserves the
partition and can only lower the score.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {X : Ω → G} {p r : ℕ}

theorem quotient_order [Finite V] (A : AddSubgroup V) :
    logOrder (V ⧸ A) + logOrder A = logOrder V := by
  unfold logOrder
  have h₁ : (Nat.card (V ⧸ A):ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  have h₂ : (Nat.card A:ℝ) ≠ 0 := (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [← Real.logb_mul h₁ h₂,← Nat.cast_mul,A.card_eq_card_quotient_mul_card_addSubgroup.symm]

theorem under_cap [Finite V] [NeZero p] (hP : ∀ x : V, p • x = 0)
    (L : ℕ) (hL : p ≤ 2^L) (M : ℝ) (nonneg : 0 ≤ M) :
    ∃ A : AddSubgroup V, logOrder A ≤ M ∧ M-logOrder A ≤ max (M-logOrder V) (L:ℝ) := by
  letI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun K : AddSubgroup V => (K : Set V)) SetLike.coe_injective
  let T := {A : AddSubgroup V | bits A ≤ M}
  have ne : (⊥ : AddSubgroup V) ∈ T := by
    change bits (⊥ : AddSubgroup V) ≤ M
    simpa only [bits,AddSubgroup.card_bot,Nat.cast_one,Real.logb_one] using nonneg
  obtain ⟨U,hU,hm⟩ := (Set.toFinite T).exists_maximalFor id T ⟨⊥,ne⟩
  refine ⟨U,hU,?_⟩
  rcases (le_top : U ≤ ⊤).eq_or_lt with h|h
  · apply le_trans _ (le_max_left _ _)
    rw [h,logOrder,AddSubgroup.card_top]
    exact le_rfl
  · apply le_trans _ (le_max_right _ _)
    obtain ⟨x,hx,_⟩ := next_element h
    by_contra! bad
    have h₁ := adjoin_bits hP L hL U x
    change (L:ℝ) < M-bits U at bad
    have ht : adjoin U x ∈ T := show bits (adjoin U x) ≤ M by linarith
    exact hx.not_ge (hm ht hx.le)

variable [Fintype Ω] [Nonempty Ω]

namespace Space
variable (S : W.Space V r) [Finite V]

omit [Nonempty Ω] in
theorem loss_restrict (A : AddSubgroup V) (μ : Law Ω)
    (hx : W.Fits X 1) (cap : 1+r ≤ W.radius) (hr : 2*r ≤ W.radius) :
    (S.restrict A).loss μ X ≤ S.loss μ X := by
  letI := Fintype.ofFinite (V ⧸ A)
  have h := (μ.cond_bounds (quotient A (S.coord X)) (S.label ∘ X)).2.trans (μ.ent_size _)
  rw [S.fine_entropy A μ hx cap hr,← Nat.card_eq_fintype_card] at h
  change _ ≤ logOrder (V ⧸ A) at h
  unfold loss
  linarith [quotient_order A]

omit [Finite V] in
theorem split_price (h : Letters W X) :
    S.objective X = 2*S.loss (Law.uniform Ω) X + Real.logb 2 (Fintype.card Ω) - logOrder V := by
  rw [objective,loss,full_entropy _ h.distinct]
  ring

theorem cover [NeZero p] (hP : ∀ v : V, p • v = 0) (h : Letters W X)
    (neg : ∀ a, ∃ b, W.view (X b) = W.view (-X a))
    (room : 3*r ≤ W.radius) (hr : 2 ≤ r)
    (L : ℕ) (hL : p ≤ 2^L) (small : S.objective X ≤ 5*(r:ℝ)/32)
    (enough : (L:ℝ) ≤ 5*(r:ℝ)/32) (gap : W.deficit X ≤ (r:ℝ)/2) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U) (T : W.Space U r),
      T.code ⊆ S.code ∧ T.Generated X ∧
      Real.logb 2 (Fintype.card Ω) - r ≤ logOrder U ∧
      logOrder U ≤ Real.logb 2 (Fintype.card Ω) ∧
      logValues (T.label ∘ X) ≤ r := by
  let M := Real.logb 2 (Fintype.card Ω)
  have hm : 0 ≤ M := (Law.uniform Ω).ent_nonneg (W.see X) |>.trans
    (full_entropy _ h.distinct).le
  obtain ⟨A,le,high⟩ := under_cap hP L hL M hm
  have lo : M-logOrder V ≤ 5*(r:ℝ)/32 := by
    have e := (abs_le.mp (S.bounds h neg room hr).1).1
    unfold M
    linarith
  have cap := high.trans (max_le lo enough)
  let D := S.restrict A
  have l : D.loss (Law.uniform Ω) X ≤ S.objective X :=
    (S.loss_restrict A _ h.short (by omega) (by omega)).trans (S.loss_price h)
  have c : D.objective X ≤ 15*(r:ℝ)/32 := by
    rw [D.split_price h]
    unfold M at cap
    linarith
  let T := D.restrict (D.trim X)
  have ht : T.objective X ≤ 15*(r:ℝ)/32 :=
    (D.trimmed_price h.short (by omega) (by omega)).1.trans c
  obtain ⟨order,labels⟩ := T.bounds h neg room hr
  refine ⟨_,_,inferInstance,T,?_,D.trimmed X,?_,(bits_cap _).trans le,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨i.val.val,rfl⟩
  · linarith [(abs_le.mp order).1,Nat.cast_nonneg (α := ℝ) r]
  · linarith [Nat.cast_nonneg (α := ℝ) r]

end Space

theorem parameters {K : ℝ} (hp : 2 ≤ p) :
    (lg p:ℝ) ≤ 5*(limit p K:ℝ)/32 ∧ K ≤ (limit p K:ℝ)/2 := by
  have hl := lg_pos hp
  have ha : 1 ≤ countScale K := by unfold countScale; omega
  have h₁ : lg p ≤ budget p K :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ ha)
  have h₂ : ⌈K⌉₊ ≤ budget p K := by
    have h : 1 ≤ complexity p K := hl.trans (Nat.le_add_right _ _)
    exact (show ⌈K⌉₊ ≤ countScale K by unfold countScale; omega).trans
      (Nat.le_mul_of_pos_right _ h)
  have h₃ : 32*lg p ≤ 5*limit p K := by unfold limit; omega
  have h₄ : 2*⌈K⌉₊ ≤ limit p K := by unfold limit; omega
  have h₅ : (32:ℝ)*lg p ≤ 5*limit p K := by exact_mod_cast h₃
  have h₆ : (2:ℝ)*⌈K⌉₊ ≤ limit p K := by exact_mod_cast h₄
  constructor <;> linarith [Nat.le_ceil K]

end QIso.Entropy.Window
