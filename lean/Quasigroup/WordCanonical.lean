import Quasigroup.WordDeficit

/-!
# The structural part of the canonical selection theorem (§6)

The conclusion refers to a table of words, not a set of coefficient
vectors. Its competitors are all actual tables in the same word ball.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words.Alphabet
open Entropy Window
universe u
variable {A V : Type u} {s p r : ℕ} {R : Rules A s} [Fintype A] [Nonempty A]
  [Fact p.Prime] (F : Alphabet R p) [AddCommGroup V]

theorem code_price (T : Table R V r) (hr : 2*r ≤ s) (room : 8*r ≤ s) (hs : 8 ≤ s) :
    T.price = F.window.price (unit p) (F.realize T hr).code := by
  have hr' : F.window.radius = s/2 := rfl
  rw [(F.realize T hr).price_eq (F.letters (by omega)).short (by omega) (by omega)]
  exact F.price T hr (by omega) (by omega)

omit [Nonempty A] in
theorem block_size (T : Table R V r) (hr : 2*r ≤ s) (room : 4*r ≤ s) (hs : 4 ≤ s) :
    logValues T.block = logValues ((F.realize T hr).label ∘ unit p) :=
  equal_count (F.blocks T hr room hs)

variable [Finite V]

theorem minimum (T : Table R V r) (hr : 2*r ≤ s) (room : 8*r ≤ s) (hs : 8 ≤ s) :
    T.Minimum ↔ F.window.Minimizes (unit p) r (F.realize T hr).code := by
  constructor
  · intro h
    refine ⟨⟨V,_,inferInstance,_,rfl⟩,?_⟩
    rintro _ ⟨U,g,f,S,rfl⟩
    have ht := h U (F.output S hr)
    rwa [F.code_price T hr room hs,F.code_price _ hr room hs,F.realizes_output] at ht
  · intro h U g f D
    rw [F.code_price T hr room hs,F.code_price D hr room hs]
    exact h.2 _ ⟨U,g,f,F.realize D hr,rfl⟩

theorem greatest (T : Table R V r) (hr : 2*r ≤ s) (room : 8*r ≤ s) (hs : 8 ≤ s) :
    T.Greatest ↔ F.window.Canonical (unit p) r (F.realize T hr).code := by
  constructor
  · intro h
    refine ⟨(F.minimum T hr room hs).mp h.1,?_⟩
    intro C hc
    obtain ⟨U,g,f,S,rfl⟩ := hc.1
    have hm : (F.output S hr).Minimum :=
      (F.minimum _ hr room hs).mpr (by rw [F.realizes_output]; exact hc)
    have he := (F.inside _ T hr).mp (h.2 U _ hm)
    rwa [F.realizes_output] at he
  · intro h
    refine ⟨(F.minimum T hr room hs).mpr h.1,?_⟩
    intro U g f D hd
    exact (F.inside _ T hr).mpr (h.2 _ ((F.minimum D hr room hs).mp hd))

include F in
theorem canonical (fit : 2^60 * budget p R.gap ≤ s) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Finite V)
      (T : Table R V (limit p R.gap)),
      T.Greatest ∧ (∀ v : V, p • v = 0) ∧ T.Generated ∧
      T.price ≤ 5*(limit p R.gap:ℝ)/32 ∧
      |logOrder V - Real.logb 2 (Fintype.card A)| ≤ T.price ∧
      logValues T.block ≤ T.price + R.gap := by
  obtain ⟨large,room⟩ := ample fit
  have gap := F.gap (by omega)
  have rw' : F.window.radius = s/2 := rfl
  have cap : 4*limit p (F.window.deficit (unit p)) ≤ F.window.radius := by
    rw [gap,rw']
    omega
  have result := (Window.canonical (exponent (A := A) (p := p))
    (F.letters (by omega)) (F.neg (by omega)) cap).2
  rw [gap] at result
  obtain ⟨V,g,f,S,opt,hp,_,lo,size,_⟩ := result
  have hr : 2*limit p R.gap ≤ s := by omega
  let T := F.output S hr
  have hc : F.window.Canonical (unit p) (limit p R.gap) (F.realize T hr).code := by
    rw [show (F.realize T hr).code = S.code from F.realizes_output S hr]
    exact opt
  have hg := (F.greatest T hr room (by omega)).mpr hc
  have he : T.price = S.objective (unit p) := by
    rw [F.code_price T hr room (by omega),show (F.realize T hr).code = S.code
      from F.realizes_output S hr,S.price_eq (F.letters (by omega)).short (by omega) (by omega)]
  have A' := Window.selection (exponent (A := A) (p := p))
    (F.letters (by omega)) (F.neg (by omega)) cap
  rw [gap] at A'
  have ht := A'.optimal_generated (F.realize T hr) hc.1
  refine ⟨V,g,f,T,hg,hp,(F.generated T hr (by omega) (by omega)).mpr ht,?_⟩
  rw [he]
  refine ⟨lo,size,?_⟩
  have e : (F.realize T hr).objective (unit p) = S.objective (unit p) :=
    (F.price T hr (by omega) (by omega)).symm.trans he
  rw [F.block_size T hr (by omega) (by omega),← e]
  have hb := ((F.realize T hr).bounds (F.letters (by omega)) (F.neg (by omega))
    (by omega) (by omega)).2
  rwa [gap] at hb

end QIso.Words.Alphabet
