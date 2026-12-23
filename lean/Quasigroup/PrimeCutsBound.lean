import Quasigroup.PrimeCutsTerminal

/-! Joint restriction under a product bound for the original actions. This gives both index and retained field bounds at once and constructs neither a common simple quotient nor a comparison of its possible Lie types. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)

variable {D} [Finite G]

theorem together (law : ClassicalFacts.{u,u,u} c)
    (m : volume D ≤ 2^a) (e : Function.Injective (fun i => (D i).p))
    (r : 43 ≤ l) (k : cutoff c a ≤ l^2) (w : a^8 < 2^((l-14)/2))
    (old : IsSolvable (start D)) :
    ∃ B : ∀ i, (D i).Answer l,
      Result (projections D B) ∧
      (joint (projections D B)).index ≤ 2^((costLog a + (l+6))*a) ∧
      (combined (projections D B)).ker.map (joint (projections D B)).subtype = kernel D ∧
      (∀ i, (last D B a i).map (B i).cut.map = ⊤) ∧
      Subgroup.pi Set.univ (last D B a) ≤ (views (projections D B)).range ∧
      l * ∑ i, Fintype.card (B i).A.I ≤ a ∧
      (∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree)) ^ l ≤ 2^a ∧
      (∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree * ((B i).U j).A.width)) ≤ 2^a := by
  obtain ⟨B,cuts⟩ := supply_exact m law (le_trans (by decide : 19 ≤ 43) r) k
  exact ⟨B,result B m e r w old,price B m,exact D B cuts,last_full B r w,last_together B m e r w,
    (few B).trans (dimensions m),(degrees B).trans m,(points B).trans m⟩

end QIso.PrimeCuts

