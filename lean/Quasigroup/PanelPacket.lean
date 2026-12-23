import Quasigroup.PanelAlternative
import Quasigroup.AssemblyRelabel
import Quasigroup.AssemblyTotal

/-! The packet of generators for one table. Its two orientations, all slot pairs and all centers are charged before deduplication. -/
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

abbrev src (i : Focus s) := i.axis.V
abbrev dst (e₀ : Move s t) (i : Focus s) := (i.send e₀).axis.V

def packet (n : ℕ) [NeZero n] [Module (ZMod n) (Cell s)] (T d : ℕ) (c : Code f d) :=
  Assembly.sheet (V := @src s) p id (product s) (centers (product s) p f n T d c)

def other (n : ℕ) [NeZero n] [Module (ZMod n) (Cell t)] (T d : ℕ)
    (c : Code f d) (j : J) :=
  Assembly.sheet (V := dst e₀) p id (target e₀)
    (lists (target e₀) p c (encode f ∘ g j) (enumeration _) (fun _ => enumeration _) n T d)

variable {c : Code f d} (v : Ready (product s) p f n T d c)

include v in
theorem paired (j : J) (e : Move s t) (same : ∀ x, g j (e.act x) = f x) :
    other f g e₀ p n T d c j =
      (packet f p n T d c).image (Assembly.switch p (components e₀ e)) :=
  Assembly.sheet_move (V := @src s) (W := dst e₀) p id (product s) _ (target e₀) _
    e.act (components e₀ e) (aligns e₀ e) (matched f g e₀ p v j e same)

include v len in
theorem packet_size : (packet f p n T d c).card ≤ T*(2*T^2)*(2^T)^Cluster.Paper.width T := by
  have a : Fintype.card (Focus s) ≤ T := by rw [width]; exact len
  refine (Assembly.sheet_count (V := @src s) p id (product s) _ v.2).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul a (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left a _)))

include v len in
theorem affordable (u : 2 ≤ T) : (packet f p n T d c).card ≤ 2^matrixBits T := by
  have y := packet_size f p len v
  have a := Assembly.batch_count p (fun _ : Unit => packet f p n T d c) u
    (by rw [Fintype.card_unit]; exact Nat.pow_pos (by omega)) (fun _ => y)
  simp only [Assembly.batch,univ_unique,singleton_biUnion] at a
  omega

end QIso.Panel

