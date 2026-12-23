import Quasigroup.ForecastTemporary

/-! Check equal size before forming a power of any target set. The ordered list is valid for every compatible prefix even if the other prefixes give entirely unrelated sets. -/
set_option autoImplicit false
namespace QIso.Forecast
open Finset Energy
universe u v w s t i j
variable {X : Type s} {Y : Type t} [AddCommGroup X] [AddCommGroup Y]
  {p : ℕ} [Fact (Nat.Prime p)] [Module (ZMod p) X] [Module (ZMod p) Y]
  {S : Finset X} {U : Finset Y} {m : ℕ}
variable {J : Type v} [DecidableEq Y] (H : Finset J) (D : J → Finset Y)
  {d T W l k : ℕ} {η : ℝ}

def proposals (p : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) Y] [DecidableEq Y]
    (H : Finset J) (D : J → Finset Y) (k m : ℕ) :=
  H.biUnion (fun j => if (D j).card = k then tuples p (D j) m else ∅)

theorem proposals_count : (proposals p H D k m).card ≤ H.card*k^m := by
  apply card_biUnion_le_card_mul
  intro j _
  split
  · rename_i h
    exact tuple_count.trans_eq (by rw [h])
  exact Nat.zero_le _

theorem proposals_indep {x : Fin m → Y} (z : x ∈ proposals p H D k m) :
    LinearIndependent (ZMod p) x := by
  obtain ⟨j,_,u⟩ := mem_biUnion.mp z
  split at u
  · exact (tuple.mp u).2
  simp at u

theorem proposals_hit [DecidableEq X] {x : Fin m → X} (h : x ∈ tuples p S m)
    {j : J} (v : j ∈ H) (e : X ≃+ Y) (z : carries e.toEquiv S (D j)) :
    e ∘ x ∈ proposals p H D S.card m := by
  have u : (D j).card = S.card := Nat.cast_injective (R := ℝ) z.size
  refine mem_biUnion.mpr ⟨j,v,?_⟩
  rw [if_pos u]
  exact move_tuple e z h

def High (p T d W l : ℕ) [Fact (Nat.Prime p)] [Module (ZMod p) X] (S : Finset X) :=
  S.card^T < 2^d ∧
    4*W*(l+1) < Module.finrank (ZMod p) (Submodule.span (ZMod p) (S : Set X))

theorem offered [DecidableEq X] (w : 1 ≤ η*W) (j : 0 < W) (u : W ≤ T) (r : 1 ≤ l)
    (y : (l+1)*W^10 ≤ d) (h : High p T d W l S) (a : H.card ≤ 2^(d*l)) :
    let L := proposals p H D S.card (W*l)
    1 ≤ W*l ∧ ((W*l:ℕ):ℝ) ≤ η*d ∧
    num L ≤ (2:ℝ)^(2*η*d*(W*l:ℕ)) ∧
    (∀ x ∈ L, LinearIndependent (ZMod p) x) ∧
    ∃ x ∈ tuples p S (W*l), ∀ z ∈ H, ∀ e : X ≃+ Y,
      carries e.toEquiv S (D z) → e ∘ x ∈ L := by
  obtain ⟨pos,small⟩ := temp_length w j r y
  have le : W*l ≤ 4*W*(l+1) :=
    Nat.mul_le_mul (by omega) (Nat.le_succ _)
  obtain ⟨x,hx⟩ := found (le.trans h.2.le)
  exact ⟨pos,small,charge w ((proposals_count H D).trans (integer_exit j u h.1 a)),
    fun _ v => proposals_indep H D v,x,hx,fun _ v => proposals_hit H D hx v⟩

end QIso.Forecast

