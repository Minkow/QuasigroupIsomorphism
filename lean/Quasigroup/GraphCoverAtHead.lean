import Quasigroup.GraphCoverPlan
import Quasigroup.CorrectEnvelope

/-! The abstract tests apply to the actual fibers of one prefix. The target side need only be bounded in size, and every possible source slot is protected by its old map family. -/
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

include same in
omit [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send (.cons b₀ e₀)).axis.V] in
theorem fibers_move (j : J) (v : j ∈ H) (e : Move s t) (b : B.V ≃+ C.V)
    (a : D j (.cons b e)) (x : Cell s) (y : B.V) :
    y ∈ fibers P x ↔ b y ∈ fibers (Q j) (e.act x) := by
  rw [fiber,fiber,← same j v _ a,Move.act_join]

include z same ρ q old len sizes primes divides base sq in
theorem at_head : Step (fibers P) (p .here) W T d η := by
  letI := first_dst b₀ e₀ p
  letI := tail_dst b₀ e₀ p
  let G (j : J) := fibers (Q j)
  have a := last_close H D b₀ e₀ p z
  have r := tail_close H D b₀ e₀ p z
  have m : ∀ b, last H D b → accepts H (fibers P) G b := by
    rintro b ⟨j,v,e,l⟩
    exact ⟨j,v,e.act,fibers_move H D P Q same j v e b l⟩
  have c : NoForms H (fibers P) G d η := by
    apply no_forms H (rest D) e₀ (tail p) (q.costs ρ) old r
    rintro j v e ⟨b,l⟩
    exact ⟨b,fibers_move H D P Q same j v e b l⟩
  have small : Fintype.card B.V ≤ 2^d := (sizes .here).2
  have other : Fintype.card C.V ≤ 2^d :=
    (Fintype.card_congr b₀.toEquiv).symm.le.trans small
  have y : Fintype.card (Cell t) ≤ 2^(d*T) := by
    rw [← Fintype.card_congr e₀.act.toEquiv,mul_comm d T]
    exact Correct.cells (by have l := len; rw [List.length_cons] at l; omega)
      (fun i => (sizes (.next i)).2)
  apply step H (fibers P) G old a m ρ q y small other (sizes .here).1 (primes .here)
    c sq base
  · intro xy
    obtain ⟨x,rfl⟩ := (along s B).surjective xy
    rw [← map_nsmul,Panel.kills p divides,map_zero]
  rw [← Fintype.card_congr (along s B).toEquiv,mul_comm d T]
  exact Correct.cells len (fun i => (sizes i).2)

end QIso.GraphCover

