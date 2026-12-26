import Supplement.Index.Choices

/-!
# Two sets of independent labels

Shears in the first row produce a family of distinct first rows.
With this row fixed, cross terms vary the second row outside the
pivot. No value at the omitted coordinate is needed.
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

abbrev ExceptAt (i : I) := {j : I // j ≠ i}

theorem except_card [Finite I] (i : I) : Nat.card (ExceptAt i) = Nat.card I - 1 := by
  letI := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change Fintype.card {j // ¬ j = i} = _
  rw [Fintype.card_subtype_compl (fun j => j = i)]
  simp

variable (A B : W → I → K → Z)

def Columns := ∀ (w : W) (i j : I), i ≠ j → ∀ a : K, ∃ v : W,
  (∀ t, A v j t = A w j t * A w i (a*t)) ∧ (∀ k, k ≠ j → A v k = A w k)

def Cross := ∀ (w : W) (i j : I), i ≠ j → ∀ a : K, ∃ v : W, A v = A w ∧
  (∀ t, B v j t = B w j t * A w i (a*t)) ∧ (∀ k, k ≠ i → k ≠ j → B v k = B w k)

def Active := ∃ w i t, A w i t ≠ 1

variable {A B}

theorem Cross.active [Nontrivial I] (c : Cross B A) (h : Active B) : Active A := by
  obtain ⟨w,i,t,n⟩ := h
  obtain ⟨j,k⟩ := exists_ne i
  obtain ⟨v,_,f,_⟩ := c w i j k.symm 1
  by_contra! e
  unfold Active at e
  push_neg at e
  exact n (by simpa [e w j t,e v j t] using (f t).symm)

theorem Columns.vary (h : Columns A) (i : I) :
    Vary (fun w => A w i) (fun w (j : ExceptAt i) => A w j.val) (fun _ => ()) := by
  intro w j a
  obtain ⟨v,b,c⟩ := h w i j.val j.property.symm a
  exact ⟨v,c _ j.property.symm,rfl,b,fun k n => c k.val (mt Subtype.ext n)⟩

theorem Cross.vary (h : Cross A B) (i : I) :
    Vary (fun w => A w i) (fun w (j : ExceptAt i) => B w j.val) A := by
  intro w j a
  obtain ⟨v,l,b,c⟩ := h w i j.val j.property.symm a
  exact ⟨v,congrFun l i,l,b,fun k n => c k.val k.property (mt Subtype.ext n)⟩

variable [Finite I] [Finite W]

theorem Columns.bound (h : Columns A) (add : ∀ w i, AdditiveLabel (A w i)) (s : Active A) :
    Nat.card K ^ (Nat.card I - 1) ≤ Nat.card W := by
  obtain ⟨w,i,t,p⟩ := s
  obtain ⟨e,_,_,k⟩ := (h.vary i).encode _ _ _ w (add w i) ⟨t,p⟩
  have inj : Function.Injective e := fun a b r => k (by dsimp; rw [r])
  rw [←except_card i,←Nat.card_fun]
  exact Nat.card_le_card_of_injective _ inj

theorem double_bound (h : Columns A) (c : Cross A B) (add : ∀ w i, AdditiveLabel (A w i))
    (s : Active A) : Nat.card K ^ ((Nat.card I - 1)*2) ≤ Nat.card W := by
  obtain ⟨w,i,t,p⟩ := s
  obtain ⟨e,l,_,k⟩ := (h.vary i).encode _ _ _ w (add w i) ⟨t,p⟩
  let F := ExceptAt i → K
  have a (v : F) : A (e v) i t ≠ 1 := by rw [show A (e v) i = A w i from l v]; exact p
  choose f _ g q using fun v : F => (c.vary i).encode _ _ _ (e v) (add (e v) i) ⟨t,a v⟩
  let z : F × F → W := fun u => f u.1 u.2
  have inj : Function.Injective z := by
    rintro ⟨u,x⟩ ⟨v,y⟩ eq
    change f u x = f v y at eq
    have b := (g u x).symm.trans ((congrArg A eq).trans (g v y))
    have r : u = v := k (by dsimp; rw [b])
    subst v
    have d : x = y := q u (by dsimp; rw [eq])
    rw [d]
  rw [←except_card i,pow_mul,sq,←Nat.card_fun,←Nat.card_prod]
  exact Nat.card_le_card_of_injective _ inj

end QIso.Supplement.Index
