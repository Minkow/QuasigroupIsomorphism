import Quasigroup.GrowthExit
import Quasigroup.SyntheticFinite

/-! Geometric alternatives on a genuine table with a known nonempty
subtable. This theorem precedes the local-to-global solver. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} {β : Type v} {P : Table α} {Q : Table β}
namespace Stage
open ZScale
variable [Fintype α] [Fintype β] (H : Stage P) {z : ℕ}

variable {n : ℕ} (A : Finset H.Orbits)

theorem alternatives (ready : Ready n z) (sub : Fintype.card α ≤ n)
    (many : 0 < A.card) (big : Real.logb 2 n / z ≤ Real.logb 2 A.card) :
    (∃ T : Finset H.Orbits, H.Rapid z T) ∨
    ∃ s : H.Slow z,
      (∃ F : (data s).Rejection A, H.root ∉ F.smaller ∧ F.args.card ≤ z^12 ∧
        (F.args.card+1:ℝ)*(8*z) ≤ Real.logb 2 F.smaller.card ∧
        Real.logb 2 F.smaller.card < Real.logb 2 A.card - (F.args.card+1:ℝ)*(8*z) ∧
        Real.logb 2 F.smaller.card ≤ H.gain F.smaller ∧
        ∀ {γ : Type u} [Fintype γ] {Q : Table γ} (K : Stage Q) (f : H.Arrow K),
          (F.candidates (A.image f.action) K.root (f.target s).third).card ≤
            Fintype.card H.Orbits ^ F.args.card ∧
          F.smaller.image f.action ∈ F.candidates (A.image f.action) K.root (f.target s).third) ∨
      (∃ L : (data s).Output A Synthetic.veblenYoung, P.Closed ↑L.extension ∧
        Real.logb 2 n / (2*z) ≤ L.growth ∧ Entropy.Window.logOrder L.selected.V ≤ 2*L.growth ∧
        Real.logb 2 L.prime ≤ 25*(z:ℝ) ∧
        (∀ d : L.selected.labels.Names, (L.U.H.generated L.embedding
          (L.picked.filter fun x => L.U.F.label x = d.val)).card ≤ H.S.card*2^(z^6)) ∧
        ∀ {γ : Type u} [Fintype γ] {Q : Table γ} (K : Stage Q) (f : H.Arrow K),
          (Parameters.pool (univ : Finset ↥(A.image f.action)) (depth z) (bound z)).card ≤
            n^(8*10^15*z^3) ∧
          ∃ Z : (f.target s).Output (A.image f.action) Synthetic.veblenYoung,
            (f.induced s rfl).Matches L Z ∧
            Z.ticket ∈ Parameters.pool univ (depth z) (bound z)) := by
  by_cases r : ∃ T, H.Rapid z T
  · exact Or.inl r
  have slow : H.Slow z := fun T e => r ⟨T,e⟩
  refine Or.inr ⟨slow,?_⟩
  by_cases ok : (data slow).accepts A
  · obtain ⟨L,_,cl,g,q,prime,size,keep⟩ := (data slow).positive_exit Synthetic.veblenYoung ready sub many big ok
    refine Or.inr ⟨L,cl,g,q,prime,size,?_⟩
    intro γ _ Q K f
    exact (keep (f.induced slow (A := A) rfl)).2
  obtain ⟨F,sz,out,lo,hi,cost,_,keep⟩ := (data slow).smaller_exit H.positive le_rfl ready.largeZ ok
  refine Or.inl ⟨F,out,sz,lo,hi,cost,?_⟩
  intro γ _ Q K f
  exact (keep (f.induced slow (A := A) rfl)).2

end Stage
end QIso.Geometry
