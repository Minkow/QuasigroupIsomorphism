import Supplement.Alternating.Motion

/-!
# Independent inversion of the joint weights

Choose one member of each two-element inverse pair. Flipping a single
coordinate preserves every other weight, including in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating
open Module Finset
universe u v w
variable {C : Type u} [Field C] {Z : Type v} [AddCommGroup Z] [Module C Z]
  {I : Type w} {k : ℕ}

def marked (a : C) : Prop := WellOrderingRel a a⁻¹

theorem invert_weight (x : Z ≃ₗ[C] Z) (h : x ^ k = 1) (odd : Odd k)
    {v : Z} {c : C} (nv : v ≠ 0) (e : x v = c • v) :
    x⁻¹ v = c⁻¹ • v ∧ (c ≠ 1 → c ≠ c⁻¹) := by
  have n : c ≠ 0 := by
    intro eq
    rw [eq,zero_smul] at e
    exact nv (x.injective (e.trans (map_zero x).symm))
  constructor
  · apply x.injective
    rw [map_smul,e,inv_smul_smul₀ n]
    exact x.apply_symm_apply _
  intro ne fixed
  have two : (x^2) v = v := by
    rw [sq,LinearEquiv.mul_apply,e,map_smul,e,smul_smul,
      show c*c = 1 from (congrArg (c * ·) fixed).trans (mul_inv_cancel₀ n),one_smul]
  have iter (m : ℕ) : ((x^2)^m) v = v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',LinearEquiv.mul_apply,ih,two]
  obtain ⟨m,rfl⟩ := odd
  have r : c • v = (1 : C) • v := by
    have a := congrArg (fun l : Z ≃ₗ[C] Z => l v) h
    change (x^(2*m+1)) v = v at a
    rw [pow_succ',pow_mul,LinearEquiv.mul_apply,iter,e] at a
    rwa [one_smul]
  exact ne (smul_left_injective C nv r)

theorem invert_mark {a : C} (ne : a ≠ a⁻¹) : marked a⁻¹ ↔ ¬ marked a := by
  unfold marked
  rw [inv_inv]
  refine ⟨fun h => asymm h,fun h => ?_⟩
  exact ((trichotomous (r := WellOrderingRel) a a⁻¹).resolve_left h).resolve_left ne

theorem prescribe (X Y : I → Z ≃ₗ[C] Z) (per : ∀ i, X i ^ k = 1)
    (odd : Odd k) (inv : ∀ i z, X i (Y i z) = Y i ((X i)⁻¹ z))
    (other : ∀ i j, i ≠ j → ∀ z, X i (Y j z) = Y j (X i z))
    (s : Finset I) {v : Z} {a : I → C} (nv : v ≠ 0) (e : ∀ i, X i v = a i • v)
    (active : ∀ i ∈ s, a i ≠ 1) (t : Finset I) :
    ∃ (z : Z) (b : I → C), z ≠ 0 ∧ (∀ i, X i z = b i • z) ∧
      (∀ i ∈ s, b i ≠ 1) ∧ ∀ i ∈ t, marked (b i) ↔ i ∈ s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨v,a,nv,e,active,by simp⟩
  | @insert i t fresh ih =>
    obtain ⟨z,b,n,f,g,r⟩ := ih
    by_cases ok : marked (b i) ↔ i ∈ s
    · refine ⟨z,b,n,f,g,fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl|hj
      · exact ok
      exact r _ hj
    have diff : b i ≠ 1 := by
      intro one
      apply ok
      rw [one,marked,inv_one]
      exact iff_of_false (irrefl _) (fun h => g i h one)
    obtain ⟨u,ne⟩ := invert_weight _ (per i) odd n (f i)
    let d (j : I) := if j = i then (b i)⁻¹ else b j
    refine ⟨Y i z,d,fun h => n ((Y i).injective (h.trans (map_zero _).symm)),?_,?_,?_⟩
    · intro j
      by_cases ji : j = i
      · rw [ji,inv,u,map_smul,show d i = (b i)⁻¹ by simp [d]]
      rw [other j i ji,f,map_smul,show d j = b j by simp [d,ji]]
    · intro j hj
      by_cases h : j = i
      · simpa [h,d] using diff
      simpa only [d,if_neg h] using g _ hj
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [show d j = (b j)⁻¹ by simp [d],invert_mark (ne diff)]
      tauto
    have ji : j ≠ i := fun l => fresh (l ▸ hj)
    rw [show d j = b j by simp [d,ji],r j hj]

end QIso.Supplement.Alternating
