import Supplement.Index.Generators

/-!
# Independent choices from one nonzero coordinate

A label is a character on a one-parameter subgroup. A nontrivial
label distinguishes all scalar multiples as functions of the
parameter. Successive shears can therefore encode a tuple.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j k l
variable {K : Type k} {I : Type i} {W : Type j} {Y : Type l} [Field K]

def AdditiveLabel (f : K → Z) := ∀ a b, f (a+b) = f a * f b

theorem separates {f : K → Z} (h : AdditiveLabel f) (n : ∃ x, f x ≠ 1)
    {a b : K} (p : ∀ t : K, f (a*t) = f (b*t)) : a = b := by
  by_contra k
  obtain ⟨x,nx⟩ := n
  let t := x/(a-b)
  have e : x+b*t = a*t := by
    have d : t*(a-b) = x := div_mul_cancel₀ x (sub_ne_zero.mpr k)
    linear_combination -d
  exact nx (mul_right_cancel (show f x * f (b*t) = 1 * f (b*t) by rw [←h,e,p,one_mul]))

variable (L : W → K → Z) (B : W → I → K → Z) (P : W → Y)

def Vary := ∀ (w : W) (j : I) (a : K), ∃ w' : W, L w' = L w ∧ P w' = P w ∧
  (∀ t, B w' j t = B w j t * L w (a*t)) ∧ (∀ k, k ≠ j → B w' k = B w k)

theorem Vary.fill (h : Vary L B P) (w : W) (r : I → K) (s : Finset I) :
    ∃ w', L w' = L w ∧ P w' = P w ∧
      (∀ j ∈ s, ∀ t, B w' j t = B w j t * L w (r j*t)) ∧
      (∀ j ∉ s, B w' j = B w j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w,rfl,rfl,by simp,fun _ _ => rfl⟩
  | @insert i s n ih =>
    obtain ⟨v,a,p,y,z⟩ := ih
    obtain ⟨u,b,q,d,g⟩ := h v i (r i)
    refine ⟨u,b.trans a,q.trans p,?_,?_⟩
    · intro j m t
      rcases Finset.mem_insert.mp m with rfl|m
      · rw [d,a,z _ n]
      · rw [g j (by rintro rfl; contradiction),y _ m]
    intro j m
    rw [Finset.mem_insert,not_or] at m
    rw [g j m.1,z _ m.2]

theorem Vary.encode [Finite I] (h : Vary L B P) (w : W) (add : AdditiveLabel (L w))
    (nz : ∃ t, L w t ≠ 1) :
    ∃ e : (I → K) → W, (∀ a, L (e a) = L w) ∧ (∀ a, P (e a) = P w) ∧
      Function.Injective (fun a => B (e a)) := by
  letI := Fintype.ofFinite I
  choose e u v h' _ using fun r => h.fill L B P w r Finset.univ
  refine ⟨e,u,v,?_⟩
  intro a b k
  funext j
  apply separates add nz
  intro t
  have d : B (e a) j t = B (e b) j t := congrFun (congrFun k j) t
  rw [h' _ _ (Finset.mem_univ _),h' _ _ (Finset.mem_univ _)] at d
  exact mul_left_cancel d

end QIso.Supplement.Index
