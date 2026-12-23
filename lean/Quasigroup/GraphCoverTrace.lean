import Quasigroup.GraphCoverLevels

/-! Inductive invariant for a single residual per level. It tracks both the final density and transport of every chart up to one permutation of the list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d n k l r : ℕ} {η ζ : ℝ}
open Plot Palette Concentration
variable {s t : Shape.{u}} {B C : Block.{u}} {J : Type w}
    (H : Finset J)

structure Trace (D : J → Move s t → Prop) (P : Cell s → Prop)
    (M : Plan s) (N : J → Plan t) (W T d : ℕ) (η : ℝ) : Prop where
  checked : Plan.Ready (tau d η) (cut W T) (rho d) M P
  amount : Plan.Bounded (capacity T) M
  each : ∀ δ ∈ levels M P, δ ≤ (cut W T:ℝ)^s.length * (density P+s.length*rho d)
  sent : ∀ j ∈ H, ∀ e, D j e → (M.names.map e.send).Perm (N j).names

theorem start (D : J → Move ([] : Shape.{u}) [] → Prop) (P : Cell ([] : Shape.{u}) → Prop) :
    Trace H D P .empty (fun _ => .empty) W T d η := by
  refine ⟨.nil,trivial,?_,?_⟩
  · simp [levels]
  exact fun _ _ _ _ => List.Perm.nil

variable (D : J → Move (B::s) (C::t) → Prop) (p : Focus (B::s) → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    (P : Cell (B::s) → Prop) (Q : J → Cell (C::t) → Prop)
    (same : ∀ j ∈ H, ∀ e, D j e → ∀ x, Q j (e.act x) ↔ P x)
    (a : Step (fibers P) (p .here) W T d η)
include a same

theorem extend_trace (M : Plan s) (N : J → Plan t)
    (tail : Trace H (rest D) (next P (p .here) W T d) M N W T d η) :
    Trace H D P (.step (top P (p .here) W T d) M)
      (fun j => .step (top (Q j) (p .here) W T d) (N j)) W T d η := by
  obtain ⟨_,u⟩ := a.pass
  refine ⟨.more a.split u tail.checked,⟨a.small,tail.amount⟩,?_,?_⟩
  · intro δ v
    rcases List.mem_cons.mp v with rfl | m
    · exact initial P
    have h := a.left
    rw [Plot.fraction] at h
    rw [List.length_cons]
    exact (tail.each _ m).trans (Plan.cumulative (positive W T)
      (show 0 ≤ rho d by unfold rho; positivity) s.length h.le)
  intro j v e m
  cases e with
  | cons b e =>
    exact extend b e (transfer H D p P Q same a j v e b m) (tail.sent j v e ⟨b,m⟩)

end QIso.GraphCover

