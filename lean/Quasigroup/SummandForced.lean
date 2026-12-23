import Quasigroup.SummandVolume
import Quasigroup.SummandExit

/-! From stable fibers and two energy estimates to an independent tuple with a charged image list. The proof uses a single partial graph and has no hidden choice of target representatives. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {b ρ τ δ η : ℝ} {m a : ℕ}
  (v : 1 ≤ s)
  (cost : Budget A K m b ρ τ (s+1))
  (u : Regular A K m b (s+1)) (low : Low A K (s+1) τ)
  (finish : (Fintype.card X:ℝ) ≤ (2:ℝ)^a*num A^(s+1))
  (cap : (2:ℝ)^a*2*m^(s+1) ≤ (2:ℝ)^k)
variable [Fact p.Prime] [Module (ZMod p) X] [Module (ZMod p) Y]
  (xs : List X) (all : ∀ x, x ∈ xs)
  {J : Type w} (H : Finset J) (U : J → Finset Y)

structure Fits (p s r l d k m : ℕ) (δ η : ℝ) : Prop where
  positive : 1 ≤ r
  room : ((r^2:ℕ):ℝ) ≤ η*d
  names : ((l+2*k+2*r:ℕ):ℝ) ≤ η*(r^2:ℕ)
  letters : ((2^(2*k)*m:ℕ):ℝ) ≤ 2^(η*d)
  nonneg : 0 ≤ δ
  gap : δ*(2*m^(s+1)*(2:ℝ)^(2*k))^3 < (1/2/p:ℝ)^(4*r^2)

include v cost u low finish cap all in
theorem forced (f : Fits p s r l d k m δ η)
    (old : H.card ≤ 2^(d*l)) (small : Fintype.card Y ≤ 2^d)
    (e : power A ≤ δ*num A^3) :
    Thinning.Images p d η (Thinning.Related H A U) := by
  let T := sumsAt A K (s+1)
  let shifts := plan T xs (2*k)
  have len : shifts.length = 2*k := length T xs _
  have y := covered T xs all (required A K cost u low finish cap)
  have n : Limited A (sumsAt A K s) K m :=
    fun x hx => Nat.cast_le (α := ℝ) |>.mp ((u s v (Nat.lt_succ_self _)).few _ hx)
  have z := graph_price A K shifts cost u low f.nonneg e
    (p := p) (r := r) (by rw [len]; exact f.gap)
  exact exit_grid A K shifts xs all H U old small n y z f.positive f.room
    (by rw [len]; exact f.names) (by rw [len]; exact f.letters)

end QIso.Summands

