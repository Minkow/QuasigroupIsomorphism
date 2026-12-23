import Quasigroup.WindowTrials

/-! Strict improvement or a larger tied extension inside a minimizer.
First interpolate by any subgroup. Keeping its observed differences
then restores the generator condition without increasing the score. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {X : Ω → G} {p r : ℕ} {C D E A : Set G}
  [Fintype Ω] [Nonempty Ω]

theorem Space.restrict_incl (S : W.Space V r) {U D : AddSubgroup V} (h : U ≤ D) :
    (S.restrict U).code ⊆ (S.restrict D).code := by
  rintro _ ⟨⟨x,hx⟩,rfl⟩
  exact ⟨⟨x,h hx⟩,rfl⟩

theorem Space.restrict_sub (S : W.Space V r) (U : AddSubgroup V) :
    (S.restrict U).code ⊆ S.code := by
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,rfl⟩

theorem Space.top_code (S : W.Space V r) : (S.restrict ⊤).code = S.code :=
  Set.Subset.antisymm (S.restrict_sub _) (by rintro _ ⟨x,rfl⟩; exact ⟨⟨x,trivial⟩,rfl⟩)

namespace Selection
variable (Q : W.Selection X r)
include Q

theorem improve [Finite V] (S : W.Space V r) (U D : AddSubgroup V)
    (gain : 2*W.price X S.code < bits D - bits U) :
    W.price X (S.restrict D).code < W.price X (S.restrict U).code := by
  have := Q.large
  have := Q.room
  have h := Q.letters
  rw [S.price_eq h.short (by omega) (by omega)] at gain
  have h₁ := (S.loss_restrict D (Law.uniform Ω) h.short (by omega) (by omega)).trans (S.loss_price h)
  letI := Fintype.ofFinite V
  have h₂ := (S.restrict U).loss_nonneg (Law.uniform Ω) h.short (by omega) (by omega)
  rw [Space.price_eq _ h.short (by omega) (by omega),Space.price_eq _ h.short (by omega) (by omega),
    Space.split_price _ h,Space.split_price _ h]
  change 2*S.objective X < logOrder D - logOrder U at gain
  linarith

theorem progress [NeZero p] (hP : ∀ x : G, p • x = 0) (L : ℕ) (hL : p ≤ 2^L)
    (small : (L:ℝ) ≤ 5*(r:ℝ)/32)
    (opt : W.Minimizes X r A) (hc : W.length r C) (lt : C < A) :
    ∃ E, W.Trial X r C E ∧ C < E ∧ W.price X E ≤ W.price X C := by
  have := Q.large
  have := Q.room
  obtain ⟨V,g,f,S,rfl⟩ := opt.1
  obtain ⟨U,rfl⟩ := hc.first S lt.le (by omega)
  have hl : L ≤ r := by
    exact_mod_cast (show (L:ℝ) ≤ r by linarith [Nat.cast_nonneg (α := ℝ) r])
  obtain ⟨D,hu,_,le,step⟩ := intermediate (S.exponent hP (by omega)) L hL (r-L)
    (show U ≤ ⊤ from le_top)
  rw [Nat.cast_sub hl] at le step
  have hd : W.length r (S.restrict D).code := ⟨_,_,inferInstance,_,rfl⟩
  obtain ⟨E,trial,_,cheap,exact'⟩ :=
    Q.replacement hd (S.restrict_incl hu) (by
      rw [Space.code_order,Space.code_order]
      change bits D - bits U ≤ r
      linarith)
  refine ⟨E,trial,?_⟩
  rcases step with e|h
  · rw [e,S.top_code] at cheap exact'
    rw [exact' (le_antisymm cheap (opt.2 _ trial.hull.ok))]
    exact ⟨lt,opt.2 _ hc⟩
  · have win := Q.improve S U D (by
      have hl' : (6:ℝ) ≤ r := by exact_mod_cast Q.large
      linarith [Q.low opt])
    have better := lt_of_le_of_lt cheap win
    exact ⟨lt_of_le_of_ne trial.hull.base (fun e => better.ne (congrArg (W.price X) e.symm)),
      better.le⟩

end Selection
end QIso.Entropy.Window
