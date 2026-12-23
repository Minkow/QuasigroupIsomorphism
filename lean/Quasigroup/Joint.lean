import Quasigroup.Products
import Quasigroup.SectionBound
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.PGroup

/-!
# Projecting a normal subgroup onto independently prescribed factors

For each surviving coordinate, intersect the normal subgroup with the
kernels of all other coordinates. Perfection preserves surjectivity.
This avoids choosing a decomposition of the normal subgroup.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Finset
namespace QIso.Overlap
open Diagonal
universe u v w
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {G : Type w} [Group G] {S D : Finset I} {f : ∀ i, G →* T i}

def Joint (S : Finset I) (f : ∀ i, G →* T i) :=
  ∀ z : ∀ i, T i, ∃ g, ∀ i ∈ S, f i g = z i

def restrict (f : ∀ i, G →* T i) (K : Subgroup G) (i : I) :=
  (f i).comp K.subtype

namespace Joint
variable (h : Joint S f)

include h
theorem subset (hd : D ⊆ S) : Joint D f := by
  intro t
  obtain ⟨x,hx⟩ := h t
  exact ⟨x,fun i hi => hx i (hd hi)⟩

theorem onto {i : I} (hi : i ∈ S) : Function.Surjective (f i) := by
  intro t
  obtain ⟨g,e⟩ := h (Function.update 1 i t)
  exact ⟨g,by simpa using e i hi⟩

theorem separated {i j : I} (hi : i ∈ S) (hj : j ∈ S) (ne : j ≠ i) :
    (f j).ker.map (f i) = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨g,e⟩ := h (Function.update 1 i t)
  exact ⟨g,MonoidHom.mem_ker.mpr (by simpa [ne] using e j hj),by simpa using e i hi⟩

variable [∀ i, IsSimpleGroup (T i)]
theorem full {K : Subgroup G} [K.Normal] {i : I} (hi : i ∈ S)
    (visible : ¬ K ≤ (f i).ker) : K.map (f i) = ⊤ :=
  ((show K.Normal from inferInstance).map (f i) (h.onto hi)).eq_bot_or_eq_top.resolve_left
    (fun e => visible ((Subgroup.map_eq_bot_iff _).mp e))

theorem isolated (nonab : ∀ i, Nonabelian (T i)) {K : Subgroup G} [K.Normal]
    {i : I} (hi : i ∈ S) (visible : ¬ K ≤ (f i).ker) (t : T i) :
    ∃ g ∈ K, f i g = t ∧ ∀ j ∈ S, j ≠ i → f j g = 1 := by
  let D := S.erase i
  let M := ⨅ j ∈ D, (f j).ker
  letI : M.Normal := normal_iInf_normal fun j => normal_iInf_normal fun _ => inferInstance
  have hm : M.map (f i) = ⊤ := Diagonal.many D (f i) (fun j => (f j).ker)
    (h.onto hi) (fun _ => inferInstance) (perfect (nonab i)) (fun j hj =>
      h.separated hi (mem_erase.mp hj).2 (mem_erase.mp hj).1)
  have hall := Diagonal.intersection (f i) K M (perfect (nonab i)) (h.full hi visible) hm
  obtain ⟨g,hg,e⟩ := Subgroup.mem_map.mp
    (show t ∈ (K ⊓ M).map (f i) by rw [hall]; trivial)
  refine ⟨g,hg.1,e,?_⟩
  intro j hj ne
  have hle : M ≤ (f j).ker := iInf₂_le j (mem_erase.mpr ⟨ne,hj⟩)
  exact MonoidHom.mem_ker.mp (hle hg.2)

theorem normal_slice (nonab : ∀ i, Nonabelian (T i)) {K : Subgroup G} [K.Normal]
    (hd : D ⊆ S) (move : ∀ i ∈ D, ¬ K ≤ (f i).ker) :
    Joint D (restrict f K) := by
  intro z
  induction D using Finset.induction_on with
  | empty => exact ⟨1,by simp⟩
  | @insert i D hi ih =>
    have hd' : D ⊆ S := (subset_insert _ _).trans hd
    obtain ⟨g,hg⟩ := ih hd' (fun j hj => move j (mem_insert_of_mem hj))
    obtain ⟨y,hy,he,off⟩ := h.isolated nonab (hd (mem_insert_self _ _))
      (move i (mem_insert_self _ _)) ((f i g.val)⁻¹*z i)
    refine ⟨g*⟨y,hy⟩,?_⟩
    intro j hj
    change f j (g.val*y) = z j
    rw [map_mul]
    rcases mem_insert.mp hj with eq|mem
    · subst j
      rw [he,mul_inv_cancel_left]
    · have ne : j ≠ i := by rintro rfl; exact hi mem
      rw [off _ (hd' mem) ne,mul_one]
      exact hg _ mem

end Joint

variable [∀ i, Nontrivial (T i)] [∀ i, Finite (T i)]

def indexSum (T : I → Type v) [∀ i, Group (T i)] [∀ i, Nontrivial (T i)]
    (S : Finset I) := ∑ i ∈ S, Real.logb 2 (leastIndex (T i))

theorem indexSum_mono (le : D ⊆ S) : indexSum T D ≤ indexSum T S :=
  sum_le_sum_of_subset_of_nonneg le (fun i _ _ =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (leastIndex_pos (T i))))

omit [∀ i, Finite (T i)] in
theorem indexSum_split (S : Finset I) (P : I → Prop) [DecidablePred P] :
    indexSum T S = indexSum T (S.filter P) + indexSum T (S.filter (fun i => ¬ P i)) :=
  (sum_filter_add_sum_filter_not S P _).symm

end QIso.Overlap
