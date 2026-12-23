import Supplement.ComponentAlgebra
import Supplement.IndexDescent

/-!
# Multiplying the dimensions of the commuting factors
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index Clifford
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} (A : Frame P K) {f : P →* F} {S : Subgroup F}

theorem width_mono [Finite V] [Finite K] {U T : Set P} (h : U ⊆ T) :
    A.width U ≤ A.width T :=
  A.conj_le 1 fun x hx => by simpa using (show x ∈ T from h hx)

def partialSet (f : P →* F) (s : Finset (Component S)) : Set P :=
  {x | ∃ i ∈ s, x ∈ piece f i}

namespace Projection
variable {A} [Finite V] [Nontrivial V] [Finite K]
  (B : Projection A f)
  (irr : (motion P.subtype ⊤).Irreducible)
  (prim : (motion P.subtype ⊤).Primitive)
  (a : Atom S) (na : Nonabelian S) (sub : S.comap f ≤ A.H)
include B irr prim a na sub

theorem partial_product (b : Component S) (s : Finset (Component S)) :
    A.width (piece f b) ^ s.card ≤ A.width (partialSet f s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero]
    exact A.width_pos _
  | @insert i s hi ih =>
    have r := B.piece_factor a na sub i
    have simple := r.simple (A.simple irr prim _ (a.normal.comap f))
    have central := r.central (A.central _ (a.normal.comap f))
    have comm : ∀ x ∈ (piece f i : Set P), ∀ y ∈ partialSet f s, x*y = y*x := by
      rintro x hx y ⟨j,hj,hy⟩
      exact B.piece_commutes a na sub (show i ≠ j from fun d => hi (d.symm ▸ hj)) x hx y hy
    have l : (piece f i : Set P) ⊆ partialSet f (insert i s) :=
      fun _ hx => ⟨i,Finset.mem_insert_self _ _,hx⟩
    have t : partialSet f s ⊆ partialSet f (insert i s) := by
      rintro _ ⟨j,hj,hy⟩
      exact ⟨j,Finset.mem_insert_of_mem hj,hy⟩
    rw [Finset.card_insert_of_notMem hi,pow_succ']
    exact (Nat.mul_le_mul (B.piece_width a na b i) ih).trans
      (product_dimension simple central (A.commute comm) (A.monotone l) (A.monotone t))

theorem total_product [Finite F] (b : Component S) :
    A.width (piece f b) ^ Nat.card (Component S) ≤ A.width (S.comap f) := by
  letI := Fintype.ofFinite (Component S)
  have h := B.partial_product irr prim a na sub b Finset.univ
  rw [Finset.card_univ,←Nat.card_eq_fintype_card] at h
  apply h.trans
  apply A.width_mono
  rintro x ⟨j,_,hx⟩
  exact piece_le f j hx

theorem multiple_bound [Finite F] (ns : ¬IsSimpleGroup S) (two : Factors.PairGeneration.{v}) :
    Nat.card (MulAut S) ≤ Nat.card K ^ (6 * A.width (S.comap f)) ∧
    Nat.card (MulAut S) ≤ Nat.card K ^ (24 * finrank K V) := by
  obtain ⟨b⟩ := Component.nonempty a
  have k := Component.multiple a ns
  have estimate := Component.aut_bound two a na b
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have h := B.total_product irr prim a na sub b
  have lo := B.piece_two sub b
  have bound := B.piece_order sub b
  exact ⟨estimate.trans (many_small hq bound lo (by omega) h),
    estimate.trans (many_large hq bound lo k (h.trans (A.width_le _)))⟩

end Projection
end QIso.Supplement.Matrix.Frame
