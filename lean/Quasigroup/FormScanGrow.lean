import Quasigroup.FormScanStep

/-! Cache an entire table at each growth step. The number of rows is bounded by the vector count, irrespective of the seed and even before verification. -/
set_option autoImplicit false
namespace QIso.FormScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [DecidableEq V] (S : List G)
set_option maxHeartbeats 620000

abbrev Bank (V : Type v) :=
  Deck.Table (fun _ : V => Deck.Table (fun _ : V => V))

@[noinline] def store (A : Deck V) (R : Table V) : Bank V :=
  A.cache (Y := fun _ => Deck.Table (fun _ : V => V)) fun x =>
    A.cache (Y := fun _ => V) (R x)

def read (C : Bank V) : Table V := fun x => (C.get x).get

omit [AddCommGroup V] [DecidableEq V] in
theorem read_store (A : Deck V) (R : Table V) : read (store A R) = R := by
  funext x y
  simp only [store,read,Deck.cache_eq]

def iterate (A : Deck V) : ℕ → Finset V → Table V → Table V
  | 0, _, R => R
  | k+1,T,R =>
    let U := expand S T
    if U = T then R else
      let C := store A (next S A T R)
      iterate A k U (read C)

variable {B : Table V} (fix : ∀ (g : G) x y, B (g • x) (g • y) = B x y)
    (diff : ∀ x z y, B (x-z) y = B x y - B z y)
include fix diff

theorem grow_eq (A : Deck V) (k : ℕ) (T : Finset V) (R : Table V)
    (h : ∀ z ∈ T, R z = B z) (x : V) (t : x ∈ grow S k T) :
    iterate S A k T R x = B x := by
  induction k generalizing T R with
  | zero => exact h x t
  | succ k ih =>
    rw [iterate]
    rw [CyclicScan.grow] at t
    by_cases j : expand S T = T
    · simp only [j,if_true] at t ⊢
      exact h x t
    simp only [if_neg j,read_store] at t ⊢
    exact ih _ _ (next_eq S fix diff A _ R h) t

end QIso.FormScan

