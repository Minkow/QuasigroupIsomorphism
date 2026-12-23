import Quasigroup.PanelSignal

/-! For one product table the only outstanding condition for the quadratic prediction is a common numbering of the retained blocks. This statement has no residual palette or intermediate-density assumption. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Forecast Plot Palette Concentration
universe u v w
variable {s t : Shape.{u}} {Z : Type v} {J : Type w} {T W d a b : ℕ} {η ζ : ℝ}
  (H : Finset J) (f : Cell s → Z) (g : J → Cell t → Z) (e₀ : Move s t)
  (p : Focus s → ℕ) [∀ i, Fact (Nat.Prime (p i))]
  [∀ i, Module (ZMod (p i)) i.axis.V]
  [∀ i, Module (ZMod (p i)) (i.send e₀).axis.V]
  (h : Costs T d η) (r : Thinning.Room d) (cap : H.card ≤ 2^Numbering.Paper.prefixBits T)
  (len : s.length ≤ T) (small : Small t d)
  (k : W ≤ T) (w : 0 < W) (inv : 1 ≤ η*W) (price : 1 ≤ ζ*W)
  (q : Thinning.Ratio η d a b) (up : η ≤ 1)
  (lg : d+2 ≤ 2^W) (ok : Middle.Window d)
variable (primes : ∀ i, p i ≤ 2^W)
  (large : ∀ i : Focus s, (2:ℝ)^(20*η*d) ≤ Fintype.card i.axis.V)
variable {n : ℕ} [NeZero n] [Module (ZMod n) (Cell s)] [Module (ZMod n) (Cell t)]
  (modulus : n ≤ 2^T) (sq : Squarefree n)
open Numbering.Paper

def PreparedTable (n : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] (T d : ℕ) (η : ℝ) :=
  ∃ c : Code f d, Ready (product s) p f n T d c ∧
    (Indexed (product s) p (centers (product s) p f n T d c) (lengthCap η) d →
      Accurate f n d)

include h r cap len small k w inv price q up lg ok primes large modulus sq in
theorem one_table : Signal H f g e₀ p d η ζ ∨ PreparedTable f p n T d η := by
  have y : Fintype.card (Focus s) ≤ T := by rw [width]; exact len
  have v : ∀ i, p i ≤ 2^T := fun i => (primes i).trans (Nat.pow_le_pow_right (by decide) k)
  by_cases j : Signal H f g e₀ p d η ζ
  · exact Or.inl j
  right
  rcases Palette.alternative (product s) p h modulus y (from_target e₀ small)
    f v k sq (target e₀) H g len inv cap with u|x|⟨c,t,a⟩
  · exact (j (unbalanced H f g e₀ p h r cap len small k w inv price q up lg ok
      primes large u)).elim
  · exact (j (overloaded H f g e₀ p x)).elim
  refine ⟨c,t,fun i => (a i).resolve_left (fun x => j (overloaded H f g e₀ p x))⟩

theorem matched {c : Code f d} (v : Ready (product s) p f n T d c)
    (j : J) (e : Move s t) (same : ∀ x, g j (e.act x) = f x) (i : Focus s) :
    Cluster.Paired e.act (Thinning.dualMap (p i) (components e₀ e i))
      (centers (product s) p f n T d c i)
      (lists (target e₀) p c (encode f ∘ g j) (enumeration _) (fun _ => enumeration _) n T d i) :=
  preserve (product s) p f (target e₀) (g j) e.act (components e₀ e)
    (aligns e₀ e) same v i

end QIso.Panel

