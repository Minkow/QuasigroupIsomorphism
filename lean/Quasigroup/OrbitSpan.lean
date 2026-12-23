import Quasigroup.DropCandidates

/-! The containing table can be much smaller than the input table.
Charge choices to the former and retain the latter for the global
scale. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.OrbitData
open Finset
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω] [Fintype Ω]
    {P : Table α} {M C : ℕ} (G : OrbitData P Ω C M)

def span (S : Finset Ω) :=
  univ.filter fun x => x ∈ P.gen {a | G.index a = G.root ∨ G.index a ∈ S}

theorem closed (S : Finset Ω) : P.Closed ↑(G.span S) := by
  simp only [span,coe_filter,mem_univ,true_and]
  exact P.gen_closed _

theorem many (S : Finset Ω) :
    M * (insert G.root S).card ≤ (G.span S).card := by
  let T := insert G.root S
  have disj : (↑T : Set Ω).PairwiseDisjoint (fibre G.index) := by
    intro x _ y _ ne
    exact disjoint_left.mpr fun a ha hb =>
      ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have sub : T.biUnion (fibre G.index) ⊆ G.span S := by
    intro a ha
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp ha
    have m : G.index a ∈ T := (mem_filter.mp h).2.symm ▸ hx
    exact mem_filter.mpr ⟨mem_univ _,P.seed _ (mem_insert.mp m)⟩
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion disj,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x _ => G.low _

theorem span_lower (S : Finset Ω) : M * S.card ≤ (G.span S).card :=
  (Nat.mul_le_mul_left _ (card_le_card (subset_insert _ _))).trans (G.many S)

include G in
theorem name_bound : M * Fintype.card Ω ≤ Fintype.card α := by
  simpa only [card_univ] using (G.span_lower univ).trans (card_le_univ _)

theorem gain (S : Finset Ω) (pos : 0 < S.card) :
    Real.logb 2 S.card ≤ Real.logb 2 (G.span S).card - Real.logb 2 M := by
  have hm : (0:ℝ) < M := by exact_mod_cast G.positive
  have hs : (0:ℝ) < S.card := by exact_mod_cast pos
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ) < M*(S.card:ℝ))
    (show (M:ℝ) * S.card ≤ (G.span S).card by exact_mod_cast G.span_lower S)
  rw [Real.logb_mul hm.ne' hs.ne'] at e
  linarith

include G in
theorem location {m : ℕ} (hm : 0 < m) (le : m ≤ M) :
    Real.logb 2 (Fintype.card Ω) ≤ Real.logb 2 (Fintype.card α) - Real.logb 2 m := by
  haveI : Nonempty Ω := ⟨G.root⟩
  have hx : (0:ℝ) < m := by exact_mod_cast hm
  have hy : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (by positivity : (0:ℝ) < m*(Fintype.card Ω:ℝ))
    (show (m:ℝ) * Fintype.card Ω ≤ Fintype.card α by
      exact_mod_cast (Nat.mul_le_mul_right _ le).trans G.name_bound)
  rw [Real.logb_mul hx.ne' hy.ne'] at e
  linarith

end QIso.Geometry.OrbitData
