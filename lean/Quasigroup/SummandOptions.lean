import Quasigroup.SummandBoard

/-! Count choices separately at each address before forming the Cartesian product. Bad prefixes fail the size check before any ordered tuple is generated. -/
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {D : ℝ} {m : ℕ} {C E : Finset Y} {e : X ≃+ Y}
  (a : carries e.toEquiv A C) (b : carries e.toEquiv B E)
variable (xs : List X) (all : ∀ x, x ∈ xs)
variable [Fact p.Prime] [Module (ZMod p) X]
variable [Module (ZMod p) Y] {n : ℕ}

def Limited (m : ℕ) := ∀ x ∈ rareSum A B K, (first A B x).card ≤ m

include a b in
theorem Limited.change (u : Limited A B K m) : Limited C E K m := by
  intro x h
  obtain ⟨x,rfl⟩ := e.surjective x
  rw [first_size a b]
  exact u _ ((rare_move K a b _).mp h)

def candidates (p : ℕ) [Fact p.Prime] [Module (ZMod p) X] (n : ℕ) (w : Board (Fin r) X) :=
  let sets := fun i => options A B K L (addresses w i)
  if ∀ i, (sets i).card ≤ n then
    (Fintype.piFinset sets).filter (fun x => Forecast.free p x = true)
  else ∅

theorem length_bound (w : Board (Fin r) X) :
    (candidates A B K L p n w).card ≤ n^(r^2) := by
  unfold candidates
  dsimp only
  split
  next u =>
    apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset]
    refine (prod_le_prod' (fun i _ => u i)).trans_eq ?_
    rw [prod_const,card_univ,Fintype.card_fin]
  exact Nat.zero_le _

theorem free {w : Board (Fin r) X} {x : Fin (r^2) → X}
    (v : x ∈ candidates A B K L p n w) :
    LinearIndependent (ZMod p) x := by
  unfold candidates at v
  dsimp only at v
  split at v
  · exact (Forecast.independent_test _).mp (mem_filter.mp v).2
  exact (notMem_empty _ v).elim

include a b in
theorem listed {w : Board (Fin r) X} (u : Limited A B K m) (z : Wins A B K L xs p w) :
    e ∘ chosen A B K L xs w ∈ candidates C E K (L.map e) p
      (2^L.length*m) (boardMap e w) := by
  have v := u.change _ _ _ a b
  have sizes (i : Fin (r^2)) :
      (options C E K (L.map e) (addresses (boardMap e w) i)).card ≤ 2^L.length*m := by
    simpa only [List.length_map] using option_count C E K (L.map e)
      (addresses (boardMap e w) i) v
  unfold candidates
  dsimp only
  rw [if_pos sizes]
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (used A B K L a b z.1),
    (Forecast.independent_test _).mpr (Numbering.eval_move e z.2)⟩

end QIso.Summands

