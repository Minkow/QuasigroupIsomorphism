import Quasigroup.AlternatingBlocks

/-!
# Product weights and the full inverse image of a subgroup

The replacement product lives in the quotient. An arbitrary splitting
of the original quotient map is neither chosen nor needed.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset Subgroup
namespace QIso.Factors
open Diagonal Overlap
universe u v
variable {I : Type v} {T : I → Type u} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    {G : Type u} [Group G] [Finite G] {S : Finset I} {f : ∀ i, G →* T i}

theorem omega_joint_eq (joint : Joint S f) (faithful : ∀ g, (∀ i ∈ S, f i g = 1) → g = 1) :
    omegaSum G = ∑ i ∈ S, omegaSum (T i) := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    haveI : Subsingleton G := ⟨fun a b =>
      (faithful a (by simp)).trans (faithful b (by simp)).symm⟩
    exact (omegaWeight.series G).trivial.trans (sum_empty.symm)
  | @insert i S hi ih =>
    have onto := joint.onto (mem_insert_self i S)
    have j : Joint S (Overlap.restrict f (f i).ker) := by
      intro z
      obtain ⟨g,hg⟩ := joint (Function.update z i 1)
      have e : f i g = 1 := by simpa using hg i (mem_insert_self _ _)
      refine ⟨⟨g,e⟩,?_⟩
      intro k hk
      have ne : k ≠ i := by rintro rfl; exact hi hk
      exact (hg k (mem_insert_of_mem hk)).trans (Function.update_of_ne ne _ _)
    have h := ih j (by
      intro g hg
      apply Subtype.ext
      apply faithful
      intro k hk
      rcases mem_insert.mp hk with e|h
      · subst k
        exact g.property
      · exact hg _ h)
    rw [omega_extension _ onto,h,sum_insert hi,add_comm]

theorem omega_product {J : Type u} [Fintype J] (U : J → Type u)
    [∀ i, Group (U i)] [∀ i, Finite (U i)] :
    omegaSum (∀ i, U i) = ∑ i, omegaSum (U i) :=
  omega_joint_eq (f := Pi.evalMonoidHom U) (fun z => ⟨z,fun _ _ => rfl⟩)
    (fun _ hg => funext fun i => hg i (mem_univ i))

omit [Finite G] in
theorem preimage_product {A B : Type*} [Group A] [Group B] (π : G →* B)
    (onto : Function.Surjective π) [IsSolvable π.ker]
    (d : A →* B) (embed : Function.Injective d) :
    ∃ (K : Subgroup G) (q : K →* A), Function.Surjective q ∧ IsSolvable q.ker := by
  let K := d.range.comap π
  let e := MonoidHom.ofInjective embed
  let q₀ : K →* d.range := (π.comp K.subtype).codRestrict _ fun g => g.property
  let q := e.symm.toMonoidHom.comp q₀
  have onto₀ : Function.Surjective q₀ := by
    intro x
    obtain ⟨g,hg⟩ := onto x.val
    exact ⟨⟨g,show π g ∈ d.range from hg.symm ▸ x.property⟩,Subtype.ext hg⟩
  have inside (g : q.ker) : g.val.val ∈ π.ker := by
    have h : e.symm (q₀ g.val) = 1 := g.property
    have h' : q₀ g.val = 1 := e.symm.injective (h.trans (map_one _).symm)
    exact MonoidHom.mem_ker.mpr (congrArg Subtype.val h')
  let k := (K.subtype.comp q.ker.subtype).codRestrict π.ker inside
  have hi : Function.Injective k := by
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun x : π.ker => x.val) h))
  exact ⟨K,q,e.symm.surjective.comp onto₀,solvable_of_solvable_injective hi⟩

structure Replacement (T : Type u) [Group T] [IsSimpleGroup T] where
  count : ℕ
  B : Type u
  [group : Group B]
  [finite : Finite B]
  [simple : IsSimpleGroup B]
  nonab : Nonabelian B
  embed : (Fin count → B) →* T
  faithful : Function.Injective embed
  cost : factorWeight T ≤ 4 * ∑ _ : Fin count, Real.logb 2 (leastIndex B)

attribute [instance] Replacement.group Replacement.finite Replacement.simple

theorem replacement_exists (T : Type u) [Group T] [Finite T] [IsSimpleGroup T]
    (nonab : Nonabelian T) : Nonempty (Replacement T) := by
  by_cases alt : ∃ l, Alternating T l
  · obtain ⟨l,h⟩ := alt
    obtain ⟨⟨f,hf⟩,bound⟩ := alternating_replacement nonab h
    let B := ULift.{u} (Alt 5)
    let e : B ≃* Alt 5 := MulEquiv.ulift
    letI : IsSimpleGroup B := e.isSimpleGroup
    let φ : (Fin (l/5) → B) →* (Fin (l/5) → Alt 5) := {
      toFun v i := e (v i)
      map_one' := funext fun _ => map_one e
      map_mul' _ _ := funext fun _ => map_mul e _ _
    }
    have hi : Function.Injective φ := fun x y he => funext fun i => e.injective (congrFun he i)
    have hn : Nonabelian B := by
      obtain ⟨x,y,ne⟩ := five_nonabelian
      exact ⟨e.symm x,e.symm y,fun he => ne (e.symm.injective (by rw [map_mul,map_mul,he]))⟩
    refine ⟨{ count := l/5, B := B, nonab := hn, embed := f.comp φ, faithful := hf.comp hi, cost := ?_ }⟩
    rwa [leastIndex_iso e]
  · refine ⟨{count := 1, B := T, nonab := nonab, embed := Pi.evalMonoidHom (fun _ : Fin 1 => T) 0, faithful := ?_, cost := ?_}⟩
    · intro x y e
      funext i
      rw [Subsingleton.elim i 0]
      exact e
    · have h := factor_pos nonab
      rw [factorWeight,if_pos nonab,degreeCost,dif_neg alt] at h ⊢
      simp only [sum_const,card_univ,Fintype.card_fin,one_smul]
      linarith

end QIso.Factors
