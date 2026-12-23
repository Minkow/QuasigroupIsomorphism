import Quasigroup.GraphCoverDichotomy
import Quasigroup.GraphCoverChanges
import Quasigroup.GraphCoverPoint

/-! Test nonzero points on the output and nonzero additive functionals on the input. The second test keeps the entire input product until a nonzero slot is identified. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
    {U : Type i} [AddCommGroup U] {V : Type j} [AddCommGroup V]
    {J : Type w} (H : Finset J)
variable [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fact p.Prime] [Module (ZMod p) U] [Module (ZMod p) V]
    (A : X → Finset U) (B : J → Y → Finset V)
    (h : Costs T d η) (cap : H.card ≤ 2^prefixBits T)
    (w : W ≤ T) (inv : 1 ≤ η*W)

def NoForms (d : ℕ) (η : ℝ) :=
  ∀ (S : Finset (X →+ ZMod (Fintype.card X)))
    (N : J → Finset (Y →+ ZMod (Fintype.card Y))),
    (∀ j ∈ H, ∀ (E : X ≃+ Y) (e : U ≃+ V), (∀ x y, y ∈ A x ↔ e y ∈ B j (E x)) →
      Cluster.Paired E (ZMod.ringEquivCongr (Fintype.card_congr E.toEquiv)).toAddEquiv
        S (N j)) → ¬Tiny S d η

variable {R : U ≃+ V → Prop} (quiet : ¬Concentration.Exit p d η ζ R)
    (matched : ∀ e, R e → accepts H A B e)
include quiet matched

omit quiet [Fact p.Prime] [Module (ZMod p) U] [Module (ZMod p) V] [Fintype X] [Fintype Y] [Fintype U] [Fintype V] in
theorem trimmed (L : ℝ) : ∀ e, R e → accepts H (Sparse.trimmed A L)
    (fun j => Sparse.trimmed (B j) L) e := by
  intro e v
  obtain ⟨j,b,E,t⟩ := matched e v
  exact ⟨j,b,E,trim A (B j) E e t L⟩

include h cap in
omit [Fintype X] [Fintype Y] [Fintype U] [Fintype V] in
theorem no_points (S : Finset U) (N : J → Finset V)
    (move : ∀ j ∈ H, ∀ (E : X ≃+ Y) (e : U ≃+ V), (∀ x y, y ∈ A x ↔ e y ∈ B j (E x)) →
      carries e.toEquiv S (N j)) :
    ¬Tiny S d η := by
  intro t
  apply quiet
  refine Or.inl (Or.inl (Thinning.restrict (point H S N h cap t) ?_))
  intro e u
  obtain ⟨j,b,E,g⟩ := matched e u
  exact ⟨j,b,move j b E e g⟩

include h cap w inv in
theorem regular {S : Energy.Scale (X × U)} (safe : NoForms H A B d η)
    (prime : p ≤ 2^T) (fiber : ∀ x, (A x).card ≤ 2^densityBits d)
    (sq : Squarefree S.m) (sz : S.n ≤ 4*(d:ℝ)^2) (ex : S.L ≤ T)
    (size : Fintype.card Y ≤ 2^(d*T)) :
    tight A p T d ∧ Good A S p T d η := by
  have a : ¬ Cluster.Overload (unit U) A T W d p := fun t =>
    quiet (Or.inl (Or.inl (Thinning.restrict (observation H A B h cap w inv size t) matched)))
  obtain ⟨b,u⟩ := analyze A h w prime fiber sq sz ex a
  refine ⟨b,?_⟩
  rcases u with t | t | t
  · exact (no_points H A B h cap quiet matched _ (fun j => points (B j) p T d)
      (fun j _ E e r => vertical A (B j) E e r b) t).elim
  · exact (safe _ (fun j => chars (B j) p T d)
      (fun j _ E e r => functional A (B j) E e r b) t).elim
  exact t

end QIso.GraphCover

