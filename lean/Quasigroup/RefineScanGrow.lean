import Quasigroup.RefineScanStep

/-! Extend a candidate refinement on the cyclic submodule. Only one value is retained per vector. -/
set_option autoImplicit false
namespace QIso.RefineScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

variable (P : V → V → V)
abbrev Values (V : Type v) := Deck.Table (fun _ : V => V)

def fill (A : Deck V) : ℕ → Finset V → Values V → Values V
  | 0, _, C => C
  | k+1, T, C =>
    let B := expand S T
    if B = T then C else
      fill A k B (A.cache (Y := fun _ => V) (next S P A T C.get))

variable {B : V → V} (fix : ∀ (g : G) x, B (g • x) = B x)
    (diff : ∀ x z, B (x+z) = B x + B z + P x z)
include fix diff

theorem fill_eq (A : Deck V) (k : ℕ) (T : Finset V) (C : Values V)
    (h : ∀ z ∈ T, C.get z = B z) (x : V) (t : x ∈ CyclicScan.grow S k T) :
    (fill S P A k T C).get x = B x := by
  induction k generalizing T C with
  | zero => exact h x t
  | succ k ih =>
    rw [fill]
    rw [CyclicScan.grow] at t
    by_cases j : expand S T = T
    · simp only [j,if_true] at t ⊢
      exact h x t
    simp only [if_neg j] at t ⊢
    refine ih _ _ ?_ t
    rw [Deck.cache_eq]
    exact next_eq S P fix diff A T C.get h

end QIso.RefineScan

