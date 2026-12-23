import Quasigroup.ClusterValid

/-! One overloaded output slot, or the exact two shape bounds consumed by the residual theorem. Only the raw relation is inspected. -/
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

def Overload (A : X → Finset Y) (T W d p : ℕ) [Fact (Nat.Prime p)]
    [∀ j, Module (ZMod p) (V j)] :=
  (∃ (x : Fin (Paper.rows d) → X) (a : Fin (width T) → X) (j : J),
    ((observed A p x a).image (π j)).card ^ T < 2^d ∧
    slotCap T W (Paper.rows d) < Module.finrank (ZMod p) (slot π p (observed A p x a) j)) ∨
  (∃ (U : Board (Fin (side d)) X) (j : J),
    ((panel A U).image (π j)).card ^ T < 2^d ∧
    panelCap T W (side d) < Module.finrank (ZMod p) (slot π p (panel A U) j))

theorem inspect (h : Valid T d η) (w : W ≤ T) (slots : Fintype.card J ≤ T)
    (base : p ≤ 2^T) (fiber : ∀ x, (A x).card ≤ 2^densityBits d)
    (fx : ∀ x, x ∈ xs) (sep : separates π) :
    Overload π A T W d p ∨
      (Tight (Interpolate.slopes (2^densityBits d) xs A) p (width T) (p^radius d) ∧
        Sparse.GridRank A (ZMod p) (Fin (side d))) := by
  rcases alternative π h.wide w slots base le_rfl fiber fx sep with t|e
  · by_cases g : Sparse.GridRank A (ZMod p) (Fin (side d))
    · exact Or.inr ⟨t,g⟩
    have cap : panelCap T W (side d)*Fintype.card J < Fintype.card (Fin (side d))^2 := by
      rw [Fintype.card_fin]
      exact panel_gap h.wide.types h.cap w slots
    obtain ⟨U,j,a,v⟩ := grid_exit π sep cap fiber g
    rw [Fintype.card_fin] at a
    exact Or.inl (Or.inr ⟨U,j,(Nat.pow_le_pow_left a _).trans_lt (panel_max h),v⟩)
  exact Or.inl (Or.inl e)

end QIso.Cluster

