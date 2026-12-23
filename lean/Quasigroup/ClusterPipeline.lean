import Quasigroup.ClusterInspections
import Quasigroup.ClusterUnion
import Quasigroup.ClusterTiny

/-! From the raw multivalued relation to a sparse uncovered set, with every intervening obstruction exposed. No center list is supplied. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {p : ℕ} [Fact p.Prime] {J : Type t} [Fintype J]
  {V : J → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module (ZMod p) (V j)]
  [∀ j, Fintype (V j)] (π : ∀ j, Y →+ V j)
variable [Module (ZMod p) Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {T W d b : ℕ} {xs : List X} {A : X → Finset Y}
open Paper
open Energy Fourier
variable {η : ℝ} {ys : List Y} {S : Scale (X × Y)}
variable (h : Valid T d η) (w : W ≤ T) (slots : Fintype.card J ≤ T)
  (base : p ≤ 2^T) (fiber : ∀ x, (A x).card ≤ 2^densityBits d)
  (fx : ∀ x, x ∈ xs) (fy : ∀ y, y ∈ ys) (sep : separates π)
  (sq : Squarefree S.m) (sz : S.n ≤ 4*(d:ℝ)^2) (bits : d+2 ≤ 2^T) (ex : S.L ≤ T)
include h w slots base fiber fx fy sep sq sz bits ex

theorem pipeline :
    let L := Interpolate.slopes (2^densityBits d) xs A
    let R := p^radius d
    let K := centerBound p T d
    let M := centers L R xs ys K
    Overload π A T W d p ∨
    (Tight L p (width T) R ∧ M.card < p^width T ∧
     (outputs L R xs ys K).card ≤ badCap p T d ∧ (errors L R xs ys K).card ≤ badCap p T d ∧
     ((∃ y ∈ outputs L R xs ys K, y ≠ 0) ∨ (∃ f ∈ errors L R xs ys K, f ≠ 0) ∨
       (Clear L R xs ys K ∧ Sparse.Conditions (K := ZMod p) (I := Fin (side d))
         S A M (tau d η) (rho d) ∧
        ((num (Sparse.values A M (tau d η)) ≤ num M * ((2:ℝ)^densityBits d/tau d η) ∧
          ∃ y ∈ Sparse.values A M (tau d η), y ≠ 0) ∨
        (Sparse.clean A M (tau d η) ∧ Sparse.keep A M (tau d η) ⊆ M ∧
          density (Sparse.missed A M (tau d η)) < rho d))))) := by
  rcases inspect π h w slots base fiber fx sep with e|⟨t,g⟩
  · exact Or.inl e
  have m := margins sq base (factor_bound sz bits ex h.wide.types) h.short h.loss
  have a := residual t fx fy m g fiber
  refine Or.inr ⟨t,?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using a

end QIso.Cluster

