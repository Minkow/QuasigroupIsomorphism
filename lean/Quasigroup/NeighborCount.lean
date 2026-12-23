import Quasigroup.SeparatedProducts

/-! Projection of the one-variable neighbourhood test, and the
first nonparallel circuit by the product count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u v
variable {X : Type u} [DecidableEq X] [Fintype X] {Y : Type v} [DecidableEq Y] [Fintype Y]
    {R : Rank X} {k K C : ℕ} {f : (Fin k → X) → Y}

def oneNeighbor (R : Rank X) (k : ℕ) (x : X) (L : List X) :=
  ∃ y, L = [y] ∧ R.Neighbor (2*k) x y

def NeighborTest (R : Rank X) (k C : ℕ) :=
  ∀ x, Captures C 1 1 R {x} (R.oneNeighbor k x)

theorem NeighborTest.rich (test : R.NeighborTest k C) : R.RichGraph k (C^2) := by
  intro x first
  obtain ⟨y,p⟩ := first
  have lo := backwards (L := [y]) (p := []) (test x) rfl ⟨y,rfl,p⟩
    (by simpa using adds_one.mpr p.2.right)
  rw [List.length_singleton,live] at lo
  have e : (fun a => live C 1 (R.oneNeighbor k x) 0 [a]) = R.Neighbor (2*k) x := by
    funext a
    simp [live,oneNeighbor]
  rw [e] at lo
  exact lo

theorem many_free (hm : 0 < Fintype.card X) (small : ∀ S : Finset X, S.card < k →
    tally (R.Has S) ≤ K) (large : 2*(k*K) ≤ Fintype.card X) :
    Fintype.card X^k ≤ 2*tally (fun t : Fin k → X => R.Adds ∅ (List.ofFn t)) := by
  have split := tally_split (r := fun _ : Fin k → X => True)
    (t := fun w => R.Adds ∅ (List.ofFn w)) (b := fun w => ¬R.Adds ∅ (List.ofFn w))
    (fun _ _ => em _)
  rw [show tally (fun _ : Fin k → X => True) = Fintype.card X^k by
    simp [tally]] at split
  have h := bad (R := R) (S := ∅) (k := k) (K := K)
    (fun S hs => small S (by simpa using hs))
  exact half (d := 1) hm (by rw [one_mul]) split h (by rwa [mul_one])

theorem first_neighbor (recovers : R.Recovers k f) (thin : R.Thin (C^2))
    (hm : 0 < Fintype.card X) (small : ∀ S : Finset X, S.card < k → tally (R.Has S) ≤ K)
    (large : 2*(k*K) ≤ Fintype.card X)
    (limit : 2*((k*C^2)^k*Fintype.card Y) < Fintype.card X^k) :
    ∃ x y, R.Neighbor (2*k) x y := by
  by_contra! none
  exact limit.not_ge ((many_free hm small large).trans
    (Nat.mul_le_mul_left _ (free_upper recovers none thin)))

theorem component_size (rich : R.RichGraph k K) {x : X}
    (first : ∃ y, R.Neighbor (2*k) x y) :
    Fintype.card X ≤ K*(R.part (2*k) x).card := by
  apply (rich x first).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  exact fun _ h => mem_part.mpr ⟨1,(mem_filter.mp h).2.1.route⟩

end QIso.Geometry.Rank
