import Quasigroup.WordIso
import Quasigroup.WindowCover

/-! The additional covering conclusion for an actual table of words. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words.Alphabet
open Entropy Window
universe u
variable {A V : Type u} {s p r : ℕ} {R : Rules A s} [Fintype A] [Nonempty A]
  [Fact p.Prime] (F : Alphabet R p) [AddCommGroup V]

omit [Nonempty A] in
theorem output_blocks (S : F.window.Space V r) (hr : 2*r ≤ s)
    (room : 4*r ≤ s) (hs : 8 ≤ s) :
    logValues (F.output S hr).block = logValues (S.label ∘ unit p) := by
  rw [F.block_size _ hr room (by omega)]
  have hw : F.window.radius = s/2 := rfl
  apply equal_count
  intro i j
  simp only [Function.comp_apply]
  rw [Space.label_mem _ (F.letters (by omega)).short (by omega) (by omega),
      Space.label_mem S (F.letters (by omega)).short (by omega) (by omega),F.realizes_output]

include F in
theorem cover_inside [Finite V] (fit : 2^60 * budget p R.gap ≤ s)
    (T : Table R V (limit p R.gap)) (hp : ∀ v : V, p • v = 0)
    (small : T.price ≤ 5*(limit p R.gap:ℝ)/32) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U)
      (D : Table R U (limit p R.gap)),
      D.Inside T ∧ D.Generated ∧ (∀ u : U, p • u = 0) ∧
      Real.logb 2 (Fintype.card A) - limit p R.gap ≤ logOrder U ∧
      logOrder U ≤ Real.logb 2 (Fintype.card A) ∧
      logValues D.block ≤ limit p R.gap := by
  obtain ⟨large,room⟩ := ample fit
  have hr : 2*limit p R.gap ≤ s := by omega
  have hw : F.window.radius = s/2 := rfl
  have prime := (Fact.out (p := p.Prime)).two_le
  obtain ⟨l,k⟩ := parameters (K := R.gap) prime
  have h := F.letters (by omega)
  have k' := (F.gap (by omega)).le.trans k
  rw [F.price T hr (by omega) (by omega)] at small
  obtain ⟨U,g,f,S,sub,gen,ord,le,labels⟩ := (F.realize T hr).cover hp h (F.neg (by omega))
    (by omega) (by omega) _ (lg_cover prime) small l k'
  refine ⟨U,g,f,F.output S hr,?_,?_,S.exponent exponent (by omega),ord,le,?_⟩
  · rwa [F.inside _ _ hr,F.realizes_output]
  · rw [F.generated _ hr (by omega) (by omega)]
    have eq : ∀ v, F.window.view ((F.realize (F.output S hr) hr).rep v) =
        F.window.view (S.rep v) := by
      intro v
      have hv : (F.encode (S.rep v)).card ≤ s := (S.short v).trans (by omega)
      exact (F.same_read ((F.length_form _).trans hv) hv).mpr (F.representation _ hv)
    rwa [Space.Generated,S.repack_atoms (U := F.realize (F.output S hr) hr) eq]
  · rwa [F.output_blocks _ _ (by omega) (by omega)]

include F in
theorem cover (fit : 2^60 * budget p R.gap ≤ s) :
    ∃ (U : Type u) (_ : AddCommGroup U) (_ : Finite U)
      (D : Table R U (limit p R.gap)),
      D.Generated ∧ (∀ u : U, p • u = 0) ∧
      Real.logb 2 (Fintype.card A) - limit p R.gap ≤ logOrder U ∧
      logOrder U ≤ Real.logb 2 (Fintype.card A) ∧
      logValues D.block ≤ limit p R.gap := by
  obtain ⟨_,_,_,T,_,hp,_,lo,_⟩ := F.canonical fit
  obtain ⟨U,g,f,D,_,h⟩ := F.cover_inside fit T hp lo
  exact ⟨U,g,f,D,h⟩

end QIso.Words.Alphabet
