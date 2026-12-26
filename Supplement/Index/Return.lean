import Supplement.Index.TwoRows

/-!
# Varying the pivot after filling the other coordinates

At most one tuple has every label off the pivot trivial. For all
other tuples a shear back to the pivot gives a further field factor
without changing those labels. The active coordinate may depend
on the first tuple. Keep the exceptional tuple as well, with
its original nonzero label at the pivot.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
universe i j k l
variable {K : Type k} {I : Type i} {W : Type j} {Z : Type l}
  [Field K] [CommGroup Z] {A B : W → I → K → Z} [Finite I] [Finite K]

theorem Columns.return_pivot (h : Columns A) (add : ∀ w i, AdditiveLabel (A w i))
    (s : Active A) :
    ∃ (L : Type (max i k)) (_ : Finite L) (f : L → W),
      Nat.card L = (Nat.card K ^ (Nat.card I - 1) - 1) * Nat.card K + 1 ∧
      Function.Injective (A ∘ f) ∧ ∀ l, ∃ i t, A (f l) i t ≠ 1 := by
  obtain ⟨w,i,t,p⟩ := s
  obtain ⟨e,pivot,_,k⟩ := (h.vary i).encode _ _ _ w (add w i) ⟨t,p⟩
  let F := ExceptAt i → K
  have omit_one : ∃ v : F, ∀ u : F, u ≠ v → ∃ j : ExceptAt i, ∃ x, A (e u) j.val x ≠ 1 := by
    by_cases z : ∃ v : F, ∀ j : ExceptAt i, ∀ x, A (e v) j.val x = 1
    · obtain ⟨v,l⟩ := z
      refine ⟨v,fun u d => ?_⟩
      by_contra! a
      exact d (k (funext fun j => funext fun x => (a j x).trans (l j x).symm))
    refine ⟨0,fun u _ => ?_⟩
    by_contra! a
    exact z ⟨u,a⟩
  obtain ⟨v,u⟩ := omit_one
  choose j x nz using fun b : ExceptAt v => u b.val b.property
  choose f move fix using fun (b : ExceptAt v) (a : K) =>
    h (e b.val) (j b).val i (j b).property a
  let g : (ExceptAt v × K) ⊕ Unit → W := Sum.elim (fun l => f l.1 l.2) (fun _ => e v)
  have out (b : ExceptAt v) (r : K) : A (f b r) ≠ A (e v) := by
    intro h
    exact b.property (k (funext fun l =>
      (fix b r l.val l.property).symm.trans (congrFun h l.val)))
  refine ⟨(ExceptAt v × K) ⊕ Unit,inferInstance,g,?_,?_,?_⟩
  · rw [Nat.card_sum,Nat.card_prod,except_card,Nat.card_unique (α := Unit)]
    unfold F
    rw [Nat.card_fun,except_card]
  · rintro (⟨b,r⟩|⟨⟩) (⟨c,s⟩|⟨⟩) eq
    case inl.inr => exact False.elim (out b r eq)
    case inr.inl => exact False.elim (out c s eq.symm)
    case inr.inr => rfl
    change A (f b r) = A (f c s) at eq
    have same : b = c := Subtype.ext (k (funext fun l =>
      (fix b r l.val l.property).symm.trans ((congrFun eq l.val).trans (fix c s l.val l.property))))
    subst c
    apply congrArg Sum.inl
    refine Prod.ext rfl (separates (add (e b.val) (j b).val) ⟨x b,nz b⟩ ?_)
    intro y
    have t := congrFun (congrFun eq i) y
    rw [move,move] at t
    exact mul_left_cancel t
  rintro (⟨b,r⟩|⟨⟩)
  case inr =>
    refine ⟨i,t,?_⟩
    change A (e v) i t ≠ 1
    rw [show A (e v) i = A w i from pivot v]
    exact p
  refine ⟨(j b).val,x b,?_⟩
  change A (f b r) (j b).val (x b) ≠ 1
  rw [fix _ _ _ (j b).property]
  exact nz b

theorem Cross.lift_row (c : Cross A B) (add : ∀ w i, AdditiveLabel (A w i)) (w : W)
    (s : ∃ i t, A w i t ≠ 1) :
    ∃ f : Fin (Nat.card K ^ (Nat.card I - 1)) → W, Function.Injective f ∧ ∀ x, A (f x) = A w := by
  obtain ⟨i,t,n⟩ := s
  obtain ⟨f,_,p,k⟩ := (c.vary i).encode _ _ _ w (add w i) ⟨t,n⟩
  let e := (Finite.equivFinOfCardEq (show Nat.card (ExceptAt i → K) =
    Nat.card K ^ (Nat.card I - 1) by rw [Nat.card_fun,except_card])).symm
  have l : Function.Injective f := fun _ _ h => k (by dsimp; rw [h])
  exact ⟨f ∘ e,l.comp e.injective,fun x => p (e x)⟩

theorem double_bound [Finite W] (h : Columns A) (c : Cross A B)
    (add : ∀ w i, AdditiveLabel (A w i)) (s : Active A) :
    ((Nat.card K ^ (Nat.card I - 1) - 1) * Nat.card K + 1) * Nat.card K ^ (Nat.card I - 1)
      ≤ Nat.card W := by
  obtain ⟨L,_,f,l,i,a⟩ := h.return_pivot add s
  let F := Fin (Nat.card K ^ (Nat.card I-1))
  choose r k t using fun x => c.lift_row add (f x) (a x)
  let g : L × F → W := fun y => r y.1 y.2
  have inj : Function.Injective g := by
    rintro ⟨x,b⟩ ⟨y,d⟩ eq
    change r x b = r y d at eq
    have bxy : x = y := i ((t x b).symm.trans ((congrArg A eq).trans (t y d)))
    subst y
    exact Prod.ext rfl (k x eq)
  have u := Nat.card_le_card_of_injective _ inj
  unfold F at u
  rwa [Nat.card_prod,l,Nat.card_fin] at u

end QIso.Supplement.Index
