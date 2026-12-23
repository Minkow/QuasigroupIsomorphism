import Quasigroup.OrbitEstimates

/-! Combine the canonical table with a coset chosen on the source
side. The estimates are stated with explicit constants and no limit on
how many indices share a name. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Words
open Entropy Window Finset Geometry.Estimates
universe u v w
variable {A : Type u} [Fintype A] [Nonempty A] {I : Type v} [DecidableEq I] {P : Type w}
    {s p m C : ℕ} {R : Rules A s} {F : Alphabet R p}
    {π : A → Option P} {D : Finset I} {name : I → P}

structure Selection (F : Alphabet R p) (π : A → Option P) (D : Finset I) (name : I → P)
    (m C : ℕ) where
  V : Type u
  [group : AddCommGroup V]
  [finite : Finite V]
  T : Table R V (limit p R.gap)
  origin : A
  greatest : T.Greatest
  generated : T.Generated
  exponent : ∀ x : V, p • x = 0
  room : 8 * limit p R.gap ≤ s
  span : 6 ≤ limit p R.gap
  maximum : ∀ w, (T.taken π D name w).card ≤ (T.taken π D name origin).card
  covers : D.card ≤ Nat.card (Set.range T.block) * (T.taken π D name origin).card
  large : Real.logb 2 (m:ℝ) ≤ Real.logb 2 ((T.taken π D name origin).card:ℝ)
    + 1 + 2 * Real.logb 2 (C:ℝ) + 21 * (limit p R.gap : ℝ) / 32
  small : logOrder V ≤ Real.logb 2 (m:ℝ) + 1 + 3 * Real.logb 2 (C:ℝ)
    + 5 * (limit p R.gap : ℝ) / 32

attribute [instance] Selection.group Selection.finite

namespace Selection
variable (U : Selection F π D name m C)

abbrev selected := U.T.taken π D name U.origin

def labels := U.T.marking F (by have := U.span; have := U.room; omega) π U.origin

omit [DecidableEq I] in
theorem chosen_iff (i : I) : i ∈ U.selected ↔ i ∈ D ∧ ∃ h, U.labels.atName (name i) h :=
  mem_filter

theorem choose_origin (F : Alphabet R p) [Fact p.Prime] (hc : 2 ≤ C) (hm : 0 < m)
    (live : m ≤ 2*C^2*D.card) (upper : Fintype.card A ≤ 2*C^3*m)
    (seen : ∀ i ∈ D, ∃ a, π a = some (name i))
    (fit : 2^60 * budget p R.gap ≤ s) : Nonempty (Selection F π D name m C) := by
  obtain ⟨V,g,f,T,great,hp,gen,price,dist,blocks⟩ := F.canonical fit
  obtain ⟨big,room⟩ := Alphabet.ample fit
  obtain ⟨v,max,hit⟩ := T.largest (by omega) π D name seen
  refine ⟨⟨V,T,v,great,gen,hp,room,big,max,hit,?_,?_⟩⟩
  · have b := retain (by omega) hm live hit
    have gap := (parameters (K := R.gap) (Fact.out (p := p.Prime)).two_le).2
    unfold logValues at blocks
    linarith
  have b := log_times (by omega) (Fintype.card_pos (α := A)) upper
  have d := (abs_le.mp dist).2
  push_cast at b
  linarith

end Selection
end QIso.Words
