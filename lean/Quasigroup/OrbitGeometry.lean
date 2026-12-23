import Quasigroup.PredicateStable

/-! The complete closure implication. 'pass' consists of the gap tests
on the updated rows and on both families of fibres, at the old values.
No monotonicity in the evaluation of a predicate is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Catalogue
open Finset Prefix Updates
universe v w
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X}
    {I : Type w} [Fintype I] {C s b p : ℕ} {J : Catalogue A I}

theorem formats (hc : 2 ≤ C) (size : b+3 ≤ s)
    (count : Fintype.card I ≤ 2 + 2*(b+1)*C^(b+3)) :
    Fintype.card I ≤ (C*s)^(3*s) := by
  have h : C ≤ C*s := Nat.le_mul_of_pos_right _ (by omega)
  have hb := Nat.mul_le_mul hc (show b+1 ≤ s by omega)
  have pos : C*s > 0 := by omega
  have h' : C^(b+3) ≤ (C*s)^s :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right pos size)
  have j : 1 ≤ (C*s)^s := Nat.one_le_pow _ _ pos
  calc
    _ ≤ 2 + 2*(b+1)*C^(b+3) := count
    _ ≤ 2 + C*s*(C*s)^s := Nat.add_le_add_left (Nat.mul_le_mul hb h') _
    _ ≤ 2 * (C*s)^(s+1) := by
      rw [pow_succ']
      have := Nat.le_mul_of_pos_right (C*s) (show 0 < (C*s)^s from j)
      omega
    _ ≤ C*s*(C*s)^(s+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (C*s)^(3*s) := by rw [← pow_succ']; exact Nat.pow_le_pow_right pos (by omega)

variable (z : X) (g : X → X → Finset X)

def Pass (J : Catalogue A I) (C s : ℕ) (z : X) (g : X → X → Finset X) (t : ℕ) :=
  let U := J.machine C s z g
  let F := U.run A C s t
  (∀ S : Finset X, S.card ≤ s → Gap A.card C S.card (U.next A C s F S).card) ∧
    gapFibres A C s F ∧ J.gaps C F

theorem stabilization (hc : 10 ≤ C) (hs : 3 ≤ s) (size : p^2 ≤ s)
    (big : (C*s)^(100*s) ≤ A.card) (width : ∀ x y, (g x y).card ≤ 3*C)
    (fm : Fintype.card I ≤ (C*s)^(3*s)) (arity : ∀ i, J.u i + J.l i ≤ p)
    (pass : ∀ t < Fintype.card X^(s+2), J.Pass C s z g t) :
    ∃ (j : ℕ) (_ : j ≤ Fintype.card X^(s+2))
      (D : Stable A s), D.F = (J.machine C s z g).run A C s j ∧
      (J.machine C s z g).next A C s D.F = D.F ∧
      D.Bounded C ∧
      (∀ S : Finset X, S.card ≤ s → ∀ x ∈ D.F S, ∀ y ∈ D.F S, g x y ⊆ D.F S) ∧
      ∀ (i : I) (P : List (↥A)), P.length = J.u i →
        D.Captured C (J.u i) (J.l i) P.toFinset (J.check D.F i P) := by
  have bound : p ≤ s := (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans size
  have ar (i : I) := (arity i).trans bound
  have t (i) (hi : i < Fintype.card X^(s+2)) :
      (J.machine C s z g).tested A C s ((J.machine C s z g).run A C s i) := by
    obtain ⟨one,two,three⟩ := pass i hi
    exact all_tests (by omega) (by omega) fm ar one two three
  obtain ⟨j,hj,e,cap⟩ := bounded_fixed hc hs big width t
  refine ⟨j,hj,stable e,rfl,e,cap,?_,captured ar e⟩
  intro S h x hx y hy u hu
  exact (fixed e h).1 (mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,hy,hu⟩⟩)

end QIso.Geometry.Catalogue
