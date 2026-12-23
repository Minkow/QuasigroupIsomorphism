import Quasigroup.GraphCoverAtHead
import Quasigroup.GraphCoverOrder

/-! Passing to the next residual requires no numbering or choice of a specific graph. The same target index survives after the projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k a b l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)
variable (D : J → Move (B::s) (C::t) → Prop)
    (b₀ : B.V ≃+ C.V) (e₀ : Move s t)
    (p : Focus (B::s) → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send (.cons b₀ e₀)).axis.V]
    (z : close H D (.cons b₀ e₀) p d η ζ)
variable (P : Cell (B::s) → Prop) (Q : J → Cell (C::t) → Prop)
    (same : ∀ j ∈ H, ∀ e, D j e → ∀ x, Q j (e.act x) ↔ P x)
    (ρ : Panel.Room d) (q : Panel.Range W T d η ζ)
    (old : H.card ≤ 2^prefixBits T)
    (len : (B::s).length ≤ T)
    (sizes : ∀ i : Focus (B::s), (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)

def top (P : Cell (B::s) → Prop) (p W T d : ℕ) := list (fibers P) p W T d

def next (P : Cell (B::s) → Prop) (p W T d : ℕ) :=
  residual P (top P p W T d)

variable (passage : Step (fibers P) (p .here) W T d η)
include same passage

omit [∀ i, Module (ZMod (p i)) (i.send (.cons b₀ e₀)).axis.V] in
theorem transfer (j : J) (v : j ∈ H) (e : Move s t) (b : B.V ≃+ C.V)
    (u : D j (.cons b e)) :
    Cluster.Paired e.act b (top P (p .here) W T d) (top (Q j) (p .here) W T d) :=
  Step.pair (fibers P) (fun j => fibers (Q j)) j passage e.act b
    (fibers_move H D P Q same j v e b u)

omit [∀ i, Module (ZMod (p i)) (i.send (.cons b₀ e₀)).axis.V] in
theorem pass (j : J) (v : j ∈ H) (e : Move s t) (u : rest D j e) (x : Cell s) :
    next (Q j) (p .here) W T d (e.act x) ↔ next P (p .here) W T d x := by
  obtain ⟨b,t⟩ := u
  exact Cluster.next_change e.act b (fibers_move H D P Q same j v e b t)
    (transfer H D p P Q same passage j v e b t) x

end QIso.GraphCover

