import Quasigroup.Sections

/-!
# The residual triple-difference theorem (§7)

The subspace Z is fixed from the boundary and the arity bound alone.
Each test may subsequently use its own good coordinates, forcing rows
and sections. No enumeration of an entire dual kernel is assumed.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Gluing
open Finset Module LinearMap Submodule
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
  {E : I → Type x} {D : J → Type y}
  [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
  [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]

def listed (T : Space E →ₗ[k] Space D) (a : ℕ) (U : Finset I) : Set (Dual k (Space D)) :=
  {l | (∃ S : Finset J, S.card ≤ 8*(1+a) ∧ Based S l) ∧ Based U (T.dualMap l)}

def Z (T : Space E →ₗ[k] Space D) (a : ℕ) : Submodule k (Dual k (Space D)) :=
  ⨆ U : Finset I, ⨆ _ : U.card ≤ 8*a, detected T (listed T a U)

theorem Z_sub (T : Space E →ₗ[k] Space D) (a : ℕ) : Z T a ≤ ker T.dualMap :=
  iSup_le fun _ => iSup_le fun _ => inf_le_right

/-- The simultaneous collection of all root comparisons. -/
theorem all_roots [FiniteDimensional k (Space D)] (T : Space E →ₗ[k] Space D)
    (a : ℕ) (y : Space D) :
    y ∈ (Z T a).dualCoannihilator ↔ ∀ U : Finset I, U.card ≤ 8*a →
      ∃ z : Space E, ∀ l ∈ listed T a U, l y = T.dualMap l z := by
  simp only [Z, dualCoannihilator_iSup_eq, mem_iInf, correct_list]

variable [DecidableEq I] [DecidableEq J] {T : Space E →ₗ[k] Space D}

structure Test (T : Space E →ₗ[k] Space D) (a : ℕ) where
  good : Finset I
  extra : Finset I
  bad : Finset I
  few : extra.card ≤ a
  covers : ∀ i, i ∉ good ∪ extra → i ∈ bad
  force : Forcing T bad a
  f : Space E →ₗ[k] Space E
  g : Space E →ₗ[k] Space E
  h : Space E →ₗ[k] Space E
  f' : Space D →ₗ[k] Space D
  g' : Space D →ₗ[k] Space D
  h' : Space D →ₗ[k] Space D
  p : I → I
  q : I → I
  r : I → I
  p' : J → J
  q' : J → J
  r' : J → J
  move1 : BlockMap f p
  move2 : BlockMap g q
  move3 : BlockMap h r
  move1' : BlockMap f' p'
  move2' : BlockMap g' q'
  move3' : BlockMap h' r'
  intertwine1 : ∀ x, T (f x) = f' (T x)
  intertwine2 : ∀ x, T (g x) = g' (T x)
  intertwine3 : ∀ x, T (h x) = h' (T x)
  good_zero : ∀ x i, i ∈ good → triple f g h x i = 0

namespace Test
variable {a : ℕ} (C : Test T a)

def δ := triple C.f' C.g' C.h'
def roots := spread3 C.extra C.p C.q C.r

omit [DecidableEq J] in
theorem roots_size : C.roots.card ≤ 8*a :=
  (spread3_size _ _ _ _).trans (Nat.mul_le_mul_left 8 C.few)

omit [DecidableEq J] in
theorem intertwine (x : Space E) : T (triple C.f C.g C.h x) = C.δ (T x) := by
  simp only [δ, triple, diff, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, map_sub, C.intertwine1, C.intertwine2, C.intertwine3]

omit [DecidableEq J] in
theorem transpose (l : Dual k (Space D)) :
    T.dualMap (C.δ.dualMap l) = (triple C.f C.g C.h).dualMap (T.dualMap l) := by
  apply LinearMap.ext
  intro x
  simp only [dualMap_apply, C.intertwine]

theorem in_same_list [Fintype I] (l : Dual k (Space D)) (j : J) :
    C.δ.dualMap (C.force.piece l j) ∈ listed T a C.roots := by
  obtain ⟨S, size, hs⟩ := C.force.row_size l j
  refine ⟨⟨spread3 S C.p' C.q' C.r', ?_, triple_based C.move1' C.move2' C.move3' hs⟩, ?_⟩
  · exact (spread3_size _ _ _ _).trans (Nat.mul_le_mul_left _ size)
  · rw [C.transpose]
    exact good_removed C.move1 C.move2 C.move3 C.good_zero
      (C.force.boundary_support _ _ _ _ C.covers)

variable [Fintype I] [Fintype J]

/-- The individual transformed pieces may have nonzero boundary.
Their sum is in the kernel on the span of a *common* list. -/
theorem transpose_in_Z (l : Dual k (Space D)) (hl : T.dualMap l = 0) :
    C.δ.dualMap l ∈ Z T a := by
  have hsub : detected T (listed T a C.roots) ≤ Z T a :=
    le_iSup_of_le C.roots (le_iSup_of_le C.roots_size le_rfl)
  apply hsub
  constructor
  · have hsum :
        (∑ j, C.δ.dualMap (C.force.piece l j)) ∈ span k (listed T a C.roots) :=
      Submodule.sum_mem _ fun j _ => subset_span (C.in_same_list l j)
    rwa [← map_sum, C.force.sum_pieces l hl] at hsum
  · change T.dualMap (C.δ.dualMap l) = 0
    rw [C.transpose, hl, map_zero]

theorem residual_zero {m : Space D} (hm : m ∈ (Z T a).dualCoannihilator) :
    (LinearMap.range T).mkQ (C.δ m) = 0 :=
  zero_on_residual T C.δ (Z T a) C.transpose_in_Z hm

/-- Undo a common conjugation. The hypotheses state invariance on the
source and preservation of the image, not equivariance of sections. -/
theorem unconjugate (m : Space D) (hm : m ∈ (Z T a).dualCoannihilator)
    (c : Space D ≃ₗ[k] Space D) (d : Space D →ₗ[k] Space D)
    (conj : ∀ x, C.δ (c x) = c (d x))
    (stable : ∀ x ∈ (Z T a).dualCoannihilator, c x ∈ (Z T a).dualCoannihilator)
    (back : ∀ y ∈ LinearMap.range T, c.symm y ∈ LinearMap.range T) :
    (LinearMap.range T).mkQ (d m) = 0 := by
  have h := (Submodule.Quotient.mk_eq_zero _).mp (C.residual_zero (stable m hm))
  rw [conj] at h
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  simpa using back _ h

end Test
end QIso.Gluing
