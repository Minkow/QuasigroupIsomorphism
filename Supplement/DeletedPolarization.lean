import Supplement.DeletedSimple

/-!
# The invariant quadratic refinement in characteristic two

Sum over unordered two-element subsets. This keeps invariance independent
of an order on the letters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module Finset
universe u
variable {I : Type u}

def pairs (T : Finset I) (x : I → ZMod 2) := ∑ s ∈ T.powersetCard 2, ∏ i ∈ s, x i

theorem insert_pair {T : Finset I} {i : I} (hi : i ∉ T) (x : I → ZMod 2) :
    pairs (insert i T) x = pairs T x + x i * ∑ j ∈ T, x j := by
  let f := fun s : Finset I => insert i s
  have away (s) (hs : s ∈ T.powersetCard 1) : i ∉ s :=
    fun t => hi ((mem_powersetCard.mp hs).1 t)
  have dis : Disjoint (T.powersetCard 2) ((T.powersetCard 1).image f) := by
    apply disjoint_left.mpr
    rintro s hs h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hi ((mem_powersetCard.mp hs).1 (mem_insert_self _ _))
  have inj : Set.InjOn f (T.powersetCard 1) := by
    intro s hs t ht e
    have w := congrArg (fun a : Finset I => a.erase i) e
    simpa [f,away s hs,away t ht] using w
  unfold pairs
  rw [powersetCard_succ_insert hi 1,sum_union dis,sum_image inj]
  congr 1
  calc
    _ = ∑ s ∈ T.powersetCard 1, x i * ∏ j ∈ s, x j :=
      sum_congr rfl (fun s hs => prod_insert (away s hs))
    _ = _ := by rw [powersetCard_one,sum_map,mul_sum]; simp

theorem cross (T : Finset I) (x y : I → ZMod 2) :
    pairs T (x+y) + (∑ i ∈ T, x i * y i) =
    pairs T x + pairs T y + (∑ i ∈ T, x i) * ∑ i ∈ T, y i := by
  induction T using Finset.induction_on with
  | empty =>
    have e : (∅ : Finset I).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
    simp [pairs,e]
  | @insert i T hi ih =>
    rw [insert_pair hi,insert_pair hi,insert_pair hi,sum_insert hi,
      sum_insert hi,sum_insert hi]
    simp only [Pi.add_apply,sum_add_distrib]
    linear_combination ih

variable [Fintype I]

def refinement (x : Aug (ZMod 2) I) := pairs univ x.val

theorem invariant (σ : Equiv.Perm I) (x : Aug (ZMod 2) I) :
    refinement (permute σ x) = refinement x := by
  unfold refinement pairs
  nth_rw 1 [←map_univ_equiv σ]
  rw [powersetCard_map,sum_map]
  refine sum_congr rfl (fun s _ => ?_)
  change (∏ i ∈ s.map σ.toEmbedding, (permute σ x).val i) = _
  rw [prod_map]
  exact prod_congr rfl (fun i _ => permute_apply σ x i)

theorem polar (x y : Aug (ZMod 2) I) :
    refinement (x+y) = refinement x + refinement y + dot x y := by
  have e := cross univ x.val y.val
  rw [show ∑ i, x.val i = 0 from LinearMap.mem_ker.mp x.property,zero_mul,add_zero] at e
  change refinement (x+y) + dot x y = refinement x + refinement y at e
  rw [←e,add_assoc,←two_mul,show (2 : ZMod 2) = 0 by simpa using ZMod.natCast_self 2,zero_mul,add_zero]

theorem constant (c : ZMod 2) :
    pairs (univ : Finset I) (fun _ => c) = ((Fintype.card I).choose 2 : ZMod 2) * c^2 := by
  unfold pairs
  calc
    _ = ∑ _ ∈ (univ : Finset I).powersetCard 2, c^2 := by
      refine sum_congr rfl (fun s hs => ?_)
      rw [prod_const,(mem_powersetCard.mp hs).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ]

end QIso.Supplement.Deletion
