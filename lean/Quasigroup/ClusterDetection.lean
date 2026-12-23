import Quasigroup.ClusterAsymptotic

/-! The observable slot test excludes a large rank-independent family of the actual enumerated slopes. -/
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
variable [Module (ZMod p) Y] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {T W d b : ℕ} {xs : List X} {A : X → Finset Y}
open Paper

def SmallTest (A : X → Finset Y) (T W d : ℕ) (p : ℕ) [Fact p.Prime]
    [∀ j, Module (ZMod p) (V j)] :=
  ∀ (x : Fin (Paper.rows d) → X) (a : Fin (width T) → X) (j : J),
    ((observed A p x a).image (π j)).card ^ T < 2^d →
    Module.finrank (ZMod p) (slot π p (observed A p x a) j) ≤ slotCap T W (Paper.rows d)

theorem detect (h : Range T (Paper.rows d) (densityBits d) d) (w : W ≤ T)
    (slots : Fintype.card J ≤ T) (base : p ≤ 2^T)
    (rate : b ≤ 2^densityBits d) (fiber : ∀ z, (A z).card ≤ b) (full : ∀ x, x ∈ xs)
    (sep : separates π) (test : SmallTest π A T W d p) :
    Excluded p (Interpolate.slopes b xs A) (width T) (p^radius d) := by
  have r : b ≤ p^densityBits d := rate.trans (Nat.pow_le_pow_left
    (Fact.out : p.Prime).two_le _)
  have y : p^(width T * Paper.rows d) ≤ p^radius d :=
    Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Paper.room h)
  refine exclude A full r y (gap h.types h.small w slots h.hits) ?_
  apply cap π A sep fiber
  intro x a j e
  exact test x a j ((Nat.pow_le_pow_left e T).trans_lt (h.threshold base rate))

theorem find_slot (h : Range T (Paper.rows d) (densityBits d) d) (w : W ≤ T)
    (slots : Fintype.card J ≤ T) (base : p ≤ 2^T)
    (rate : b ≤ 2^densityBits d) (fiber : ∀ z, (A z).card ≤ b) (full : ∀ x, x ∈ xs)
    (sep : separates π)
    (pack : ¬ Excluded p (Interpolate.slopes b xs A) (width T) (p^radius d)) :
    ∃ (x : Fin (Paper.rows d) → X) (a : Fin (width T) → X) (j : J),
      ((observed A p x a).image (π j)).card ^ T < 2^d ∧
      slotCap T W (Paper.rows d) < Module.finrank (ZMod p) (slot π p (observed A p x a) j) := by
  have no : ¬SmallTest π A T W d p :=
    fun t => pack (detect π h w slots base rate fiber full sep t)
  unfold SmallTest at no
  push_neg at no
  exact no

end QIso.Cluster

