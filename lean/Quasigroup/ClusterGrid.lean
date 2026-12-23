import Quasigroup.ClusterTheorem
import Quasigroup.SparseAlternative

/-! The grid check observes every allowed output. No choice of a single value per input appears in this check. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
variable {p : ℕ} [Fact p.Prime] {J : Type t} [Fintype J]
  {V : J → Type w} [∀ j, AddCommGroup (V j)] [∀ j, Module (ZMod p) (V j)]
  [∀ j, Fintype (V j)] (π : ∀ j, Y →+ V j)
variable [Module (ZMod p) Y] [Fintype Y]
  {T W d b : ℕ} {xs : List X} {A : X → Finset Y}
open Paper Energy
variable {I : Type i} [Fintype I]

def panel (A : X → Finset Y) (U : Board I X) :=
  univ.biUnion fun c => A (atCell U c)

omit [Fintype Y] [AddCommGroup Y] in
theorem panel_size (fiber : ∀ x, (A x).card ≤ b) (U : Board I X) :
    (panel A U).card ≤ Fintype.card I^2*b := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ b (fun c _ => fiber (atCell U c))).trans
  rw [smul_eq_mul,card_univ,Fintype.card_prod,sq]

omit [Fintype Y] [AddCommGroup Y] in
theorem panel_point (U : Board I X) (c : I × I) (y : Y)
    (m : y ∈ A (atCell U c)) : y ∈ panel A U :=
  mem_biUnion.mpr ⟨c,mem_univ _,m⟩

theorem grid {k : ℕ} (sep : separates π)
    (cap : k*Fintype.card J < Fintype.card I^2)
    (fiber : ∀ x, (A x).card ≤ b)
    (test : ∀ (U : Board I X) (j : J),
      ((panel A U).image (π j)).card ≤ Fintype.card I^2*b →
      Module.finrank (ZMod p) (slot π p (panel A U) j) ≤ k) :
    Sparse.GridRank A (ZMod p) I := by
  intro U
  let H := AddSubgroup.closure (panel A U : Set Y)
  let S := H.toZModSubmodule p
  refine ⟨S,?_,fun c y m => AddSubgroup.subset_closure (panel_point U c y m)⟩
  have h : Nat.card S ≤ p^(k*Fintype.card J) :=
    joint π sep _ fun j => test U j (card_image_le.trans (panel_size fiber U))
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card] at h
  exact lt_of_le_of_lt ((Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h) cap

theorem grid_exit {k : ℕ} (sep : separates π)
    (cap : k*Fintype.card J < Fintype.card I^2)
    (fiber : ∀ x, (A x).card ≤ b)
    (h : ¬Sparse.GridRank A (ZMod p) I) :
    ∃ (U : Board I X) (j : J), ((panel A U).image (π j)).card ≤ Fintype.card I^2*b ∧
       k < Module.finrank (ZMod p) (slot π p (panel A U) j) := by
  by_contra! fail
  exact h (grid π sep cap fiber fail)

end QIso.Cluster

