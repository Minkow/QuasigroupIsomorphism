import Quasigroup.GraphCoverCovered
import Quasigroup.CorrectPanel

/-! At a table without a slot exit, the correction rule and the single residual recursion give an exact reconstruction from restrictions of strictly smaller arity. The list of charts is canonical up to permutation. -/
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
variable {Z : Type v} [DecidableEq Z]
    (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t) (p : Focus s → ℕ)
    [∀ i, Fact (Nat.Prime (p i))]
    [∀ i, Module (ZMod (p i)) i.axis.V]
    [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]

structure Room (d : ℕ) : Prop where
  panel : Panel.Room d
  enough : ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) → Distance.Enough T d
  retained : Reserve d

theorem room : ∀ᶠ d : ℕ in atTop, Room d := by
  filter_upwards [Panel.room,Distance.enough,reserve] with d v u y
  exact ⟨v,u,y⟩

def same (j : J) (e : Move s t) := ∀ x, g j (e.act x) = f x

omit [DecidableEq Z] in
theorem protected_slots (v : ¬ Panel.Signal H f g e₀ p d η ζ) :
    close H (same f g) e₀ p d η ζ := by
  intro i h
  apply v
  refine ⟨i,h.restrict ?_⟩
  rintro _ ⟨e,⟨j,m,b⟩,rfl⟩
  exact ⟨j,m,e,b,rfl⟩

variable [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]

def plan (p : Focus s → ℕ) (n W T d : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] :=
  build W T d p (Correct.mistake n T d f)

def Exact (n W T d : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)] :=
  let M := plan f p n W T d
  let N := fun j => plan (g j) (labels e₀ p) n W T d
  (∃ K : Key s Z, Distance.FitsKey f n d K ∧ K.evaluate = Correct.predict n T d f) ∧
    Covered M (Correct.mistake n T d f) T d ∧
    Restore.run (Plot.rows M.names (Plot.restrict f)) (Correct.predict n T d f) = f ∧
    ∀ j ∈ H, ∀ e, same f g j e →
      (M.names.map e.send).Perm (N j).names ∧
      Restore.run (Plot.rows (N j).names (Plot.restrict (g j))) (Correct.predict n T d (g j)) =
        g j

variable (ρ : Room d) (q : Panel.Range W T d η ζ)
    (bound : H.card ≤ 2^prefixBits T) (len : s.length ≤ T)
    (sizes : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V ∧
      Fintype.card i.axis.V ≤ 2^d)
    (primes : ∀ i, p i ≤ 2^W) (divides : ∀ i, p i ∣ n)
    (base : n ≤ 2^T) (sq : Squarefree n)
include ρ q bound len sizes primes divides base sq

theorem exact_table (v : ¬ Panel.Signal H f g e₀ p d η ζ) : Exact H f g e₀ p n W T d := by
  have u := (Panel.table H f g e₀ p ρ.panel q bound len sizes primes divides base sq).resolve_left v
  obtain ⟨b,c⟩ := Correct.certified f (ρ.enough T q.ceiling) sq base u
  let P := Correct.mistake n T d f
  let Q := fun j => Correct.mistake n T d (g j)
  have y (j : J) (_ : j ∈ H) (e : Move s t) (m : same f g j e) (x : Cell s) :
      Q j (e.act x) ↔ P x := Correct.align_mistake sq base e.act m x
  have r := descent H (same f g) e₀ p bound (protected_slots H f g e₀ p v) P Q y ρ.panel q len
    sizes primes divides base sq
  have a := finish H r (q.costs ρ.panel) q.width ρ.retained len c
  refine ⟨b,a,Plot.from_error _ _ _ a.covers,?_⟩
  intro j m e t
  exact ⟨r.sent j m e t,Plot.from_error _ _ _ (carry H r a.covers j m e t (y j m e t))⟩

end QIso.GraphCover

