import Quasigroup.ClusterListed
import Quasigroup.ClusterBudget
import Quasigroup.ClusterGrid

/-! No center list or rank metric is supplied as an oracle. The two defect lists and the frequent offsets are distinct possible obstructions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {D : X → Finset Y} {b R r p : ℕ} {xs : List X} {ys : List Y}
  [Fact p.Prime] [Module (ZMod p) Y] {I : Type i} [Fintype I] [DecidableEq I]
  {γ τ : ℝ} {S : Energy.Scale (X × Y)}
open Energy Fourier

def Margins (S : Scale (X × Y)) (p : ℕ) [Fact p.Prime] (I : Type i) [Fintype I]
    (b R r : ℕ) (τ γ : ℝ) :=
  Squarefree S.m ∧ 0 < b ∧ 0 < γ ∧ 0 < τ ∧
  (((R^(4*r))^2:ℕ) : ℝ)*τ < (b:ℝ)⁻¹ ∧ lossFactor S (gridValue (ZMod p) I γ)*(b:ℝ)⁻¹ ≤ γ

variable (t : Tight (Interpolate.slopes b xs D) p r R) (fx : ∀ x, x ∈ xs)
  (fy : ∀ y, y ∈ ys) (m : Margins S p I b R r τ γ) (h : Sparse.GridRank D (ZMod p) I)
include t fx fy m h

omit [DecidableEq I] in
theorem conditions (a : Clear (Interpolate.slopes b xs D) R xs ys (R^(4*r))) :
    Sparse.Conditions (K := ZMod p) (I := I) S D
      (centers (Interpolate.slopes b xs D) R xs ys (R^(4*r))) τ γ := by
  obtain ⟨kill,pos,good,u,q,c⟩ := m
  exact ⟨kill,good,u,h,_,_,list fx fy pos le_rfl t a,q,c⟩

theorem residual (fiber : ∀ x, (D x).card ≤ b) :
    let A := Interpolate.slopes b xs D
    let K := R^(4*r)
    let M := centers A R xs ys K
    M.card < p^r ∧ (outputs A R xs ys K).card ≤ p^r*K^4 ∧
    (errors A R xs ys K).card ≤ p^r*K^4 ∧
    ((∃ y ∈ outputs A R xs ys K, y ≠ 0) ∨ (∃ f ∈ errors A R xs ys K, f ≠ 0) ∨
    (Clear A R xs ys K ∧ Sparse.Conditions (K := ZMod p) (I := I) S D M τ γ ∧
      ((num (Sparse.values D M τ) ≤ num M * (b/τ) ∧ ∃ y ∈ Sparse.values D M τ, y ≠ 0) ∨
      (Sparse.clean D M τ ∧ Sparse.keep D M τ ⊆ M ∧ density (Sparse.missed D M τ) < γ)))) := by
  intro A K M
  refine ⟨centers_bound t _ _ _,outputs_bound t fx fy,errors_bound t fx fy,?_⟩
  by_cases a : Clear A R xs ys K
  · have v := conditions t fx fy m h a
    exact Or.inr (Or.inr ⟨a,v,Sparse.alternative D M τ S v
      (show Sparse.thin D b from fun x => Nat.cast_le.mpr (fiber x))⟩)
  have z : (∃ y ∈ outputs A R xs ys K, y ≠ 0) ∨ (∃ f ∈ errors A R xs ys K, f ≠ 0) := by
    by_contra! e
    exact a e
  exact z.imp_right Or.inl

end QIso.Cluster

