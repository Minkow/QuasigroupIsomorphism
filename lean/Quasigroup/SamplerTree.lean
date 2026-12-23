import Quasigroup.SamplerRare

/-! Cut a cell by one more fiber, permitting the trivial cut. Keep sets of points rather than lists of equations. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [DecidableEq X] [Fintype X] {Y : Type v} [DecidableEq Y]
  (M : Finset (X → Y))

def children (S : Finset X) : Finset (Finset X) :=
  insert S (M.biUnion fun f => univ.image fun a => S.filter fun x => f x = f a)

theorem one_child {f : X → Y} (hf : f ∈ M) (S : Finset X) (a : X) :
    (S.filter fun x => f x = f a) ∈ children M S :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨f,hf,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩)

theorem branching (S : Finset X) :
    (children M S).card ≤ M.card * Fintype.card X + 1 := by
  apply (card_insert_le _ _).trans
  exact Nat.add_le_add_right
    (card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans_eq card_univ)) _

def tree (S : Finset X) : ℕ → Finset (Finset X)
  | 0 => {S}
  | k+1 => (children M S).biUnion fun T => tree T k

theorem keep (S : Finset X) (k : ℕ) : S ∈ tree M S k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => exact mem_biUnion.mpr ⟨S,mem_insert_self _ _,ih⟩

theorem cells (S : Finset X) (k : ℕ) :
    (tree M S k).card ≤ (M.card*Fintype.card X+1)^k := by
  induction k generalizing S with
  | zero => rw [tree,card_singleton,pow_zero]
  | succ k ih =>
    rw [tree,pow_succ']
    exact (card_biUnion_le_card_mul _ _ _ (fun T _ => ih T)).trans
      (Nat.mul_le_mul_right _ (branching M S))

def small (b : ℕ) :=
  (tree M univ (bits (4*b))).filter fun S => 4*b*S.card ≤ Fintype.card X

theorem thin (b : ℕ) : Thin b (small M b) :=
  fun _ h => (mem_filter.mp h).2

theorem count_small (b : ℕ) (h : M.card ≤ Fintype.card X) :
    (small M b).card ≤ (Fintype.card X^2+1)^bits (4*b) := by
  refine (card_filter_le _ _).trans ((cells _ _ _).trans ?_)
  rw [sq]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _

end QIso.Sampler

