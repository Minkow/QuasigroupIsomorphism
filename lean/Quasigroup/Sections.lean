import Quasigroup.Sparse

/-!
# One section per batch (§7)

The forcing hypothesis is injectivity on the output coordinate when
all other coordinates are zero. We construct a right inverse on duals.
The chosen right inverse depends only on the batch, never on the row
where a correction is used.
-/
set_option autoImplicit false
noncomputable section
namespace QIso.Gluing
open Finset Module
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
  [DecidableEq I] [DecidableEq J] {E : I → Type x} {D : J → Type y}
  [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
  [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
  {T : Space E →ₗ[k] Space D}

def entry (T : Space E →ₗ[k] Space D) (j : J) (i : I) : E i →ₗ[k] D j :=
  (LinearMap.proj j).comp (T.comp (LinearMap.single k E i))

structure Forcing (T : Space E →ₗ[k] Space D) (B : Finset I) (a : ℕ) where
  row : J → Finset I
  root : I → J
  arity : ∀ j, (row j).card ≤ a
  localizes : ∀ j i, i ∉ row j → entry T j i = 0
  unique : ∀ v ∈ B, Function.Injective (entry T (root v) v)
  only_bad : ∀ v ∈ B, ∀ i ∈ B, i ≠ v → i ∉ row (root v)

namespace Forcing
variable {B : Finset I} {a : ℕ} (P : Forcing T B a)

omit [DecidableEq J] in
theorem outside (j : J) (i : I) (hi : i ∉ P.row j) (l : Dual k (D j)) :
    atSlot k E i (T.dualMap (onSlot k D j l)) = 0 := by
  apply LinearMap.ext
  intro z
  change l (entry T j i z) = 0
  rw [P.localizes j i hi, LinearMap.zero_apply, map_zero]

omit [DecidableEq J] in
def localSection (i : I) : Dual k (E i) →ₗ[k] Dual k (D (P.root i)) :=
  if h : i ∈ B then (dual_section _ (P.unique i h)).choose else 0

def lift (i : I) : Dual k (E i) →ₗ[k] Dual k (Space D) :=
  (onSlot k D (P.root i)).comp (P.localSection i)

omit [DecidableEq J] in
theorem right_inverse (i : I) (hi : i ∈ B) (l : Dual k (E i)) :
    atSlot k E i (T.dualMap (P.lift i l)) = l := by
  change (entry T (P.root i) i).dualMap (P.localSection i l) = l
  rw [localSection, dif_pos hi]
  exact (dual_section _ (P.unique i hi)).choose_spec l

omit [DecidableEq J] in
theorem no_leak (i : I) (hi : i ∈ B) (v : I) (hv : v ∈ B) (ne : v ≠ i)
    (l : Dual k (E i)) : atSlot k E v (T.dualMap (P.lift i l)) = 0 :=
  P.outside (P.root i) v (P.only_bad i hi v hv ne) (P.localSection i l)

/-- A single linear operator adjusts all rows. -/
def adjust : Dual k (Space D) →ₗ[k] Dual k (Space D) :=
  LinearMap.id - ∑ i ∈ B, (P.lift i).comp ((atSlot k E i).comp T.dualMap)

omit [DecidableEq J] in
theorem formula (l : Dual k (Space D)) :
    P.adjust l = l - ∑ i ∈ B, P.lift i (atSlot k E i (T.dualMap l)) := by
  simp only [adjust, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.comp_apply]

omit [DecidableEq J] in
theorem bad_zero (l : Dual k (Space D)) (v : I) (hv : v ∈ B) :
    atSlot k E v (T.dualMap (P.adjust l)) = 0 := by
  rw [P.formula, map_sub, map_sum, map_sub, map_sum]
  rw [sum_eq_single_of_mem v hv (fun i hi hne => P.no_leak i hi v hv (Ne.symm hne) _)]
  rw [P.right_inverse v hv, sub_self]

omit [DecidableEq J] in
theorem fix_relation (l : Dual k (Space D)) (hl : T.dualMap l = 0) :
    P.adjust l = l := by
  simp [P.formula, hl]

def piece (l : Dual k (Space D)) (j : J) : Dual k (Space D) :=
  P.adjust (onSlot k D j (atSlot k D j l))

theorem row_support (l : Dual k (Space D)) (j : J) :
    Based (insert j ((P.row j).image P.root)) (P.piece l j) := by
  intro z hz
  rw [piece, P.formula, LinearMap.sub_apply, LinearMap.sum_apply, on_apply,
    hz j (mem_insert_self _ _), map_zero]
  have zero (i : I) (_ : i ∈ B) :
      P.lift i (atSlot k E i (T.dualMap (onSlot k D j (atSlot k D j l)))) z = 0 := by
    by_cases hi : i ∈ P.row j
    · have e := hz _ (mem_insert_of_mem (mem_image_of_mem P.root hi))
      rw [lift, LinearMap.comp_apply, on_apply, e, map_zero]
    · rw [P.outside j i hi, map_zero, LinearMap.zero_apply]
  rw [sum_eq_zero zero, sub_self]

theorem row_size (l : Dual k (Space D)) (j : J) :
    ∃ S : Finset J, S.card ≤ 1+a ∧ Based S (P.piece l j) := by
  refine ⟨_, ?_, P.row_support l j⟩
  have h1 := card_insert_le j ((P.row j).image P.root)
  have h2 : ((P.row j).image P.root).card ≤ (P.row j).card := card_image_le
  have h3 := P.arity j
  omega

theorem sum_pieces [Fintype J] (l : Dual k (Space D)) (hl : T.dualMap l = 0) :
    ∑ j, P.piece l j = l := by
  unfold piece
  rw [← map_sum, dual_parts, P.fix_relation l hl]

theorem boundary_support [Fintype I] (l : Dual k (Space D)) (j : J)
    (G S : Finset I) (exhaust : ∀ i, i ∉ G ∪ S → i ∈ B) :
    Based (G ∪ S) (T.dualMap (P.piece l j)) :=
  based_of_outside fun i hi => P.bad_zero _ i (exhaust i hi)

end Forcing
end QIso.Gluing
