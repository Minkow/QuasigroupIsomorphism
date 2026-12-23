import Quasigroup.GraphCoverTrace

/-! Descend to the arity-zero table without introducing a branching factor for the preceding graph set. This also verifies the unary boundary by the same graph calculation. -/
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
variable (D : J → Move s t → Prop) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
    (h : Costs T d η) (bound : H.card ≤ 2^prefixBits T) (z : close H D e₀ p d η ζ)
variable (P : Cell s → Prop) (Q : J → Cell t → Prop)
    (same : ∀ j ∈ H, ∀ e, D j e → ∀ x, Q j (e.act x) ↔ P x)
    (ρ : Panel.Room d) (q : Panel.Range W T d η ζ)
    (len : s.length ≤ T)
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)

include bound z same ρ q len sizes primes divides base sq

theorem descent :
    Trace H D P (build W T d p P) (fun j => build W T d (labels e₀ p) (Q j)) W T d η := by
  induction e₀ with
  | nil => exact start H D P
  | @cons B C s t b e ih =>
    letI := tail_dst b e p
    have u := at_head H D b e p z P Q same ρ q bound len sizes primes divides base sq
    let P' := next P (p .here) W T d
    let Q' := fun j => next (Q j) (p .here) W T d
    have l : s.length ≤ T := by rw [List.length_cons] at len; omega
    have a := tail_close H D b e p z
    have g := ih (rest D) (tail p) a P' Q' (pass H D p P Q same u) l
      (fun i => sizes (.next i)) (fun i => primes (.next i)) (fun i => divides (.next i))
    rw [make]
    simp_rw [target]
    exact extend_trace H D p P Q same u _ _ g

end QIso.GraphCover

