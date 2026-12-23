import Quasigroup.OmegaProduct

/-!
# A smaller weight for the linear step

Use log least index even for alternating simple factors. The larger
alternating degree is recovered later by the disjoint five-letter
embedding in the socle of the table group.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Overlap Finset
universe u
variable {G H : Type u} [Group G] [Group H]

def indexWeight : Weight.{u} where
  value T _ _ := if Nonabelian T then Real.logb 2 (leastIndex T) else 0
  iso := by
    intro G H _ _ _ _ e
    rw [comm_iso e,leastIndex_iso e]

def indexMass (G : Type u) [Group G] [Finite G] := indexWeight.total G

theorem index_simple [Finite G] [IsSimpleGroup G] (h : Nonabelian G) :
    indexMass G = Real.logb 2 (leastIndex G) := by
  rw [indexMass,(indexWeight.series G).simple]
  exact if_pos h

theorem index_compare [fin : Finite G] : 0 ≤ indexMass G ∧ indexMass G ≤ omegaSum G := by
  suffices ∀ x, Series indexWeight G x → 0 ≤ x ∧ x ≤ omegaSum G from
    this _ (indexWeight.series G)
  intro x m
  revert fin
  induction m with
  | nil =>
    intro _
    exact ⟨le_rfl,omega_nonneg _⟩
  | @step G T _ _ _ x q hq _ ih =>
    intro _
    letI := Finite.of_surjective _ hq
    rw [omega_extension q hq]
    have h : 0 ≤ indexWeight.value T ∧ indexWeight.value T ≤ omegaSum T := by
      by_cases hn : Nonabelian T
      · have h₀ := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
          (show (1:ℝ) ≤ leastIndex T by exact_mod_cast (leastIndex_pos T))
        rw [omega_simple,show indexWeight.value T = _ from
          ((indexWeight.series T).simple.symm.trans (index_simple hn))]
        exact ⟨h₀,(factor_bounds hn).1⟩
      · rw [show indexWeight.value T = 0 from if_neg hn]
        exact ⟨le_rfl,omega_nonneg _⟩
    exact ⟨add_nonneg ih.1 h.1,add_le_add ih.2 h.2⟩

theorem index_bits [Finite G] : indexMass G ≤ bits G :=
  index_compare.2.trans ((omega_le_xi G).trans (xi_le_bits G))

theorem index_soluble (G : Type u) [Group G] [Finite G] [IsSolvable G] :
    indexMass G = 0 :=
  le_antisymm (index_compare.2.trans (omega_soluble G).le) index_compare.1

theorem index_normal [Finite G] (N : Subgroup G) [N.Normal] :
    indexMass G = indexMass N + indexMass (G ⧸ N) := by
  have h := indexWeight.extension (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
  rwa [QuotientGroup.ker_mk'] at h

theorem index_image [Finite G] [Finite H] (f : G →* H) :
    indexMass G = indexMass f.ker + indexMass f.range := by
  have h := indexWeight.extension f.rangeRestrict f.rangeRestrict_surjective
  rwa [MonoidHom.ker_rangeRestrict] at h

variable {I : Type u} {T : I → Type u} [∀ i, Group (T i)] [∀ i, Finite (T i)]
  [∀ i, IsSimpleGroup (T i)]

theorem index_joint [Finite G] (nonab : ∀ i, Nonabelian (T i)) {S : Finset I}
    {f : ∀ i, G →* T i} (j : Joint S f) : indexSum T S ≤ indexMass G := by
  induction S using Finset.induction_on generalizing G with
  | empty => simpa [indexSum] using (index_compare (G := G)).1
  | @insert i S hi ih =>
    have onto := j.onto (mem_insert_self _ _)
    have e : indexMass G = indexMass (f i).ker + indexMass (T i) :=
      indexWeight.extension _ onto
    have h : Joint S (Overlap.restrict f (f i).ker) :=
      j.normal_slice nonab (subset_insert _ _) (by
        intro k hk le
        have h₀ := j.separated (mem_insert_of_mem hk) (mem_insert_self i S)
          (show i ≠ k by rintro rfl; exact hi hk)
        exact bot_ne_top (((Subgroup.map_eq_bot_iff _).mpr le).symm.trans h₀))
    rw [e,index_simple (nonab i),add_comm,indexSum,sum_insert hi]
    exact add_le_add le_rfl (ih h)

def IndexMassBound (c : ℝ) := ∀ (E : Type u) [Group E] [Finite E] (p : ℕ), p.Prime →
    (∀ x y : E, x*y = y*x) → (∀ x : E, x^p = 1) →
    ∀ H : Subgroup (MulAut E), indexMass H ≤ c*Real.logb 2 (Nat.card E)

theorem IndexMassBound.index {c : ℝ} (h : IndexMassBound.{u} c) : IndexBound.{u} c := by
  intro I T gt ft st nonab E ge fe p hp comm power H S f j
  exact (index_joint nonab j).trans (h E p hp comm power H)

end QIso.Factors
