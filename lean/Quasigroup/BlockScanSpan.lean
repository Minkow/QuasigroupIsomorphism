import Quasigroup.SmallMoveQuotient

/-! Materialize the prime-field span by subtraction on a finite additive table. The construction uses neither the characteristic nor a row-reduction oracle. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V] [Fintype V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

open CyclicScan

def hull (A : Finset V) :=
  grow ([] : List (AddAut V)) (Fintype.card V) (insert 0 A)

theorem sits (A : Finset V) : A ⊆ hull A :=
  (Finset.subset_insert _ _).trans (contains _ _ _)

theorem zero_hull (A : Finset V) : 0 ∈ hull A :=
  contains _ _ _ (Finset.mem_insert_self _ _)

theorem sub_hull (a : x ∈ hull A) (b : y ∈ hull A) : x-y ∈ hull A := by
  have e : expand ([] : List (AddAut V)) (hull A) = hull A :=
    settles _ _ _ (Nat.le_add_right ..)
  exact e ▸ (member _ (hull A) _).mpr (.inr ⟨x,a,.inl ⟨y,b,rfl⟩⟩)

def addHull (A : Finset V) : AddSubgroup V where
  carrier := hull A
  zero_mem' := zero_hull A
  add_mem' := by
    intro x y a b
    simpa only [zero_sub,sub_neg_eq_add] using sub_hull a (sub_hull (zero_hull A) b)
  neg_mem' := fun a => by simpa only [zero_sub] using sub_hull (zero_hull A) a

omit [Fintype V] in
theorem bounded (U : Submodule (ZMod p) V) (n : ℕ) (A : Finset V)
    (h : ∀ x ∈ A, x ∈ U) :
    ∀ x ∈ grow ([] : List (AddAut V)) n A, x ∈ U := by
  induction n generalizing A with
  | zero => exact h
  | succ n ih =>
    rw [grow]
    split
    · exact h
    apply ih
    intro x a
    rcases (member _ _ _).mp a with k|⟨y,t,⟨z,q,rfl⟩|⟨g,m,_⟩⟩
    · exact h _ k
    · exact U.sub_mem (h _ t) (h _ q)
    · simp [Schreier.letters] at m

theorem hull_iff (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] :
    x ∈ hull A ↔ x ∈ span (ZMod p) (A : Set V) := by
  constructor
  · refine bounded _ _ _ ?_ x
    intro y m
    rcases Finset.mem_insert.mp m with rfl|h
    · exact zero_mem _
    · exact subset_span h
  · have t : span (ZMod p) (A : Set V) ≤ (addHull A).toZModSubmodule p :=
      span_le.mpr (fun _ h => sits _ h)
    exact fun e => t e

end QIso.BlockScan

