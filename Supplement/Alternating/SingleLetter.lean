import Supplement.Alternating.Splitting
import Supplement.PermutationSection

/-!
# Moving one letter of a vector with small support

Here support means pointwise fixation by the complementary subgroup.
For a displacement, a second choice of the moving permutation will
later let us discard every letter except its source and target.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Equiv Finset
universe v
variable {G I V : Type v} [Group G] [AddCommGroup V]
  {σ : G →* Perm I} {ρ : G →* AddAut V} {S : Finset I} {a b : I} {v : V}

def Supported (σ : G →* Perm I) (ρ : G →* AddAut V) (v : V) (S : Finset I) : Prop :=
  ∀ g, (∀ i ∈ S, σ g i = i) → ρ g v = v

theorem Supported.agree (m : Supported σ ρ v S) {x y : G}
    (e : ∀ i ∈ S, σ x i = σ y i) : ρ x v = ρ y v := by
  have h := m (y⁻¹*x) (fun i hi => by
    rw [map_mul,map_inv,Perm.mul_apply,e i hi,Perm.inv_apply_self])
  rw [map_mul,map_inv] at h
  change (ρ y).symm (ρ x v) = v at h
  exact (ρ y).symm_apply_eq.mp h

theorem Supported.single (m : Supported σ ρ v S) (mv : ∃ g, ρ g v ≠ v) :
    ∃ (F : Finset I) (i : I) (g : G), F.card < S.card ∧ i ∉ F ∧ σ g i ∉ F ∧
      i ≠ σ g i ∧ Supported σ ρ v (insert i F) ∧ (∀ j ∈ F, σ g j = j) ∧ ρ g v ≠ v := by
  let P := S.powerset.filter (Supported σ ρ v)
  obtain ⟨A,t,least⟩ := P.exists_min_image Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),m⟩⟩
  obtain ⟨l,s⟩ := mem_filter.mp t
  have sub := mem_powerset.mp l
  have nonempty : A.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro emp
    obtain ⟨g,e⟩ := mv
    exact e (s g (by simp [emp]))
  obtain ⟨i,hi⟩ := nonempty
  have small := card_lt_card (erase_ssubset hi)
  have miss : ¬ Supported σ ρ v (A.erase i) := fun k =>
    small.not_ge (least _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),k⟩))
  unfold Supported at miss
  push_neg at miss
  obtain ⟨g,e,n⟩ := miss
  have ne : i ≠ σ g i := by
    intro q
    apply n
    apply s g
    intro j hj
    by_cases u : j = i
    · rw [u,q.symm]
    exact e j (mem_erase.mpr ⟨u,hj⟩)
  refine ⟨A.erase i,i,g,small.trans_le (card_le_card sub),notMem_erase _ _,?_,ne,?_,e,n⟩
  · intro k
    exact ne ((σ g).injective (e _ k).symm)
  rwa [insert_erase hi]

variable [Fintype I]

theorem Cover.send (h : Cover σ) (large : 84 ≤ Fintype.card I)
    (n : S.card ≤ 20) (x : a ∉ S) (y : b ∉ S) :
    ∃ t : G, σ t a = b ∧ ∀ i ∈ S, σ t i = i := by
  by_cases eq : a = b
  · exact ⟨1,by rw [map_one,Perm.one_apply,eq],fun i _ => by rw [map_one,Perm.one_apply]⟩
  have room : (insert a (insert b S)).card + 2 ≤ Fintype.card I := by
    have := card_insert_le a (insert b S)
    have := card_insert_le b S
    omega
  obtain ⟨i,j,ne,r,s⟩ := spare_pair room
  simp only [mem_insert,not_or] at r s
  obtain ⟨g,e⟩ := h.lift (π := swap a b * swap i j)
    (by rw [Perm.sign_mul,Perm.sign_swap eq,Perm.sign_swap ne,Int.units_mul_self])
  refine ⟨g,?_,fun z m => ?_⟩
  · rw [e,Perm.mul_apply,swap_apply_of_ne_of_ne (Ne.symm r.1) (Ne.symm s.1),swap_apply_left]
  have miss (w : I) (mw : w ∉ S) : z ≠ w := fun l => mw (l ▸ m)
  rw [e,Perm.mul_apply,swap_apply_of_ne_of_ne (miss i r.2.2) (miss j s.2.2),
    swap_apply_of_ne_of_ne (miss a x) (miss b y)]

end QIso.Supplement.Alternating
