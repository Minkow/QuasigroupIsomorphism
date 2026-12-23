import Quasigroup.PanelWindow
import Quasigroup.PlotSparse

/-! Run the common graph test before assigning any matrix names. Preserve the checked rank condition also in the successful branch, for transporting all graph centers. -/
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
open Palette
variable [Fintype X] [Fintype U] [Fact p.Prime] [Module (ZMod p) U]
    (A : X → Finset U)

def tight (p T d : ℕ) := Cluster.Tight (slopes A (enumeration X) d) p (width T) (p^radius d)

def clear (p T d : ℕ) := Cluster.Clear (slopes A (enumeration X) d)
  (p^radius d) (enumeration X) (enumeration U) (centerBound p T d)

def graphs (p T d : ℕ) := selected p A (enumeration X) (enumeration U) T d
def points (p T d : ℕ) := vertical p A (enumeration X) (enumeration U) T d
def chars (p T d : ℕ) := additive (horizontal p A (enumeration X) (enumeration U) T d)

def Good (S : Energy.Scale (X × U)) (p T d : ℕ) [Fact p.Prime] [Module (ZMod p) U] (η : ℝ) :=
  (graphs A p T d).card < p^width T ∧ clear A p T d ∧
  Sparse.Conditions (K := ZMod p) (I := Fin (side d))
    S A (graphs A p T d) (tau d η) (rho d)

theorem analyze {S : Energy.Scale (X × U)} (h : Costs T d η) (w : W ≤ T)
    (prime : p ≤ 2^T) (fiber : ∀ x, (A x).card ≤ 2^densityBits d)
    (sq : Squarefree S.m) (sz : S.n ≤ 4*(d:ℝ)^2) (ex : S.L ≤ T)
    (safe : ¬Cluster.Overload (unit U) A T W d p) :
    tight A p T d ∧
      (Tiny (points A p T d) d η ∨ Tiny (chars A p T d) d η ∨ Good A S p T d η) := by
  have j : Fintype.card Unit ≤ T := by
    rw [Fintype.card_unit]; have v := h.window.types; omega
  have a : Cluster.separates (unit U) := fun _ _ e => congrFun e ()
  obtain ⟨b,c⟩ := (Cluster.inspect (unit U) h.valid w j prime fiber (Palette.all _) a).resolve_left safe
  refine ⟨b,?_⟩
  have z := Cluster.residual b (Palette.all _) (Palette.all _)
    (Forecast.margins h.toConfig prime sq sz ex) c fiber
  obtain ⟨count,small,low,bad|bad|⟨u,v,_⟩⟩ := z
  · exact Or.inl ⟨rank_price h (small.trans (defect_price h prime)),bad⟩
  · obtain ⟨f,i,nz⟩ := bad
    obtain ⟨L,e⟩ := Cluster.actual_errors b (Palette.all _) (Palette.all _) f i
    refine Or.inr (Or.inl ⟨rank_price h ((add_count _).trans
      (low.trans (defect_price h prime))),L,(additive_iff L).mpr ?_,?_⟩)
    · rw [e]; exact i
    intro r
    exact nz (e.symm.trans (congrArg DFunLike.coe r))
  exact Or.inr (Or.inr ⟨count,u,v⟩)

end QIso.GraphCover

