import Quasigroup.LinearSection

/-!
# Transitive action with a soluble normal subgroup (§8)

Take orbits of a minimal normal subgroup with nontrivial image inside
the given soluble group. Its image is elementary abelian. All factors
detected by the block kernel are charged on one such orbit. The rest
are charged on the orbit set. The sum of logarithms telescopes.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv Finset
namespace QIso.Overlap
open Diagonal
universe u v w t
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)] [∀ i, IsSimpleGroup (T i)]
    {G : Type w} [Group G] {S : Finset I} {f : ∀ i, G →* T i}
    {α : Type t} {ρ : G →* Perm α} {R M : Subgroup G} {p : ℕ} {c : ℝ}

theorem cell_charge [Finite α] (linear : LinearEstimate.{u,v,t} T c)
    (nonab : ∀ i, Nonabelian (T i)) (joint : Joint S f)
    (trans : Transitive ρ R) (zero : ∀ i ∈ S, R ≤ (f i).ker)
    (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker)
    [M.Normal] (le : M ≤ R) (e : ElementaryImage ρ M p)
    (b : Cells.Index ρ M) :
    let P := Cells.system ρ M
    indexSum T (S.filter (fun i => ¬ P.K ≤ (f i).ker)) ≤
      c*Real.logb 2 (Nat.card ↥(P.Fibre b)) := by
  let P := Cells.system ρ M
  let D := S.filter (fun i => ¬ P.K ≤ (f i).ker)
  letI : Finite (Cells.Index ρ M) := Finite.of_surjective _ P.onto
  letI := P.one_fibre b
  have sub : D ⊆ S := filter_subset _ _
  have j : Joint D (restrict f P.K) := joint.normal_slice nonab sub (fun _ hi => (mem_filter.mp hi).2)
  refine (P.part_elementary b e).charge linear (Cells.part_transitive ρ M b) j ?_ ?_
  · intro i hi g hg
    exact zero i (sub hi) (le hg)
  · intro i hi
    exact P.read _ (nonab i) trans (zero i (sub hi)) (acts i (sub hi)) (j.onto hi) b

theorem trivial_joint (trans : Transitive ρ R) (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker)
    (h : R ≤ ρ.ker) (joint : Joint S f) : S = ∅ := by
  have fix (x y : α) : x = y := by
    obtain ⟨g,hg,e⟩ := trans x y
    rwa [MonoidHom.mem_ker.mp (h hg),Perm.one_apply] at e
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨t,ne⟩ := exists_ne (1 : T i)
  obtain ⟨g,hg⟩ := joint.onto hi t
  have he : ρ g = 1 := Perm.ext fun _ => fix _ _
  exact ne (hg.symm.trans (MonoidHom.mem_ker.mp (acts i hi (MonoidHom.mem_ker.mpr he))))

variable [Finite G] [R.Normal] [IsSolvable R]

/-- Only inclusion of R in the kernel is required. In particular the
action on the set of blocks need not be faithful. -/
theorem transitive_bound [Finite α] [Nonempty α] (linear : LinearEstimate.{u,v,t} T c)
    (hc : 0 ≤ c) (nonab : ∀ i, Nonabelian (T i)) (joint : Joint S f)
    (trans : Transitive ρ R) (zero : ∀ i ∈ S, R ≤ (f i).ker)
    (acts : ∀ i ∈ S, ρ.ker ≤ (f i).ker) :
    indexSum T S ≤ c*Real.logb 2 (Nat.card α) := by
  induction hcard : Nat.card α using Nat.strong_induction_on generalizing α S with
  | h n ih =>
    by_cases moved : R ≤ ρ.ker
    · rw [trivial_joint trans acts moved joint,indexSum,sum_empty,← hcard]
      exact mul_nonneg hc (Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (Nat.card_pos (α := α))))
    obtain ⟨M,p,hn,le,m,e⟩ := visible moved
    let P := Cells.system ρ M
    let B := Cells.Index ρ M
    letI : Finite B := Finite.of_surjective _ P.onto
    let b := P.q (Classical.arbitrary α)
    letI : Nonempty B := ⟨b⟩
    let D := S.filter (fun i => P.K ≤ (f i).ker)
    have sub : D ⊆ S := filter_subset _ _
    have smaller : Nat.card B < n := hcard ▸ Cells.fewer ρ M m trans
    have outer : indexSum T D ≤ c*Real.logb 2 (Nat.card B) :=
      ih _ smaller (joint.subset sub) (P.transitive trans)
        (fun i hi => zero i (sub hi)) (fun i hi => (mem_filter.mp hi).2) rfl
    have inner := cell_charge linear nonab joint trans zero acts le e b
    rw [← hcard,P.split_size trans b,mul_add,indexSum_split S (fun i => P.K ≤ (f i).ker)]
    exact add_le_add outer inner

end QIso.Overlap
