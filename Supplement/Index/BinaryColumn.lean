import Supplement.Index.Choices

/-!
# Column operations with binary labels

A column with a nontrivial first entry can prescribe the entire
first row except at the pivot. If the second entry at the pivot
is trivial, this does not change the second row.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Subgroup MulAction
universe u v w
variable {G : Type u} [Group G] {Z : Type v} [CommGroup Z] {X : Type w} [MulAction G X]
universe i j
variable {I : Type i} {W : Type j}
namespace Binary

theorem two {A : Type*} {x y : A} (d : Nat.card A = 2) (n : x ≠ y) (t : A) :
    t = x ∨ t = y := by
  letI := Nat.finite_of_card_ne_zero (d.trans_ne (by decide))
  letI := Fintype.ofFinite A
  have h : ({x,y} : Finset A) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair n,←Nat.card_eq_fintype_card,d])
  have u : t ∈ ({x,y} : Finset A) := h.symm ▸ Finset.mem_univ t
  simpa using u

theorem equal (d : Nat.card Z = 2) {x y : Z} (p : x ≠ 1) (q : y ≠ 1) : x = y :=
  (two d q x).resolve_right p

theorem square (d : Nat.card Z = 2) (x : Z) : x*x = 1 := by
  by_cases e : x = 1
  · simp [e]
  exact (two d e (x*x)).resolve_left fun n => e (mul_left_cancel (n.trans (mul_one _).symm))

theorem change (d : Nat.card Z = 2) {x y z : Z} (p : x ≠ y) (q : z ≠ 1) : x*z = y :=
  (two d p (x*z)).resolve_left fun n => q (mul_left_cancel (n.trans (mul_one _).symm))

variable (A B : W → I → Z)
def Acts : Prop := ∀ (w : W) (i j : I), i ≠ j → ∃ v,
  A v j = A w j * A w i ∧ B v j = B w j * B w i ∧
  (∀ k, k ≠ j → A v k = A w k) ∧ ∀ k, k ≠ j → B v k = B w k

variable {A B}
theorem Acts.symm (h : Acts A B) : Acts B A := by
  intro w i j n
  obtain ⟨v,a,b,c,d⟩ := h w i j n
  exact ⟨v,b,a,d,c⟩

theorem Acts.fill (h : Acts A B) (d : Nat.card Z = 2) (w : W) {i : I} (p : A w i ≠ 1)
    (f : I → Z) (e : f i = A w i) (s : Finset I) :
    ∃ v, (∀ k ∈ s, A v k = f k) ∧ A v i = A w i ∧ (B w i = 1 → B v = B w) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨w,by simp,rfl,fun _ => rfl⟩
  | @insert j s m ih =>
    obtain ⟨u,t,r,l⟩ := ih
    by_cases c : A u j = f j
    · exact ⟨u,fun k k' => (Finset.mem_insert.mp k').elim (fun y => y.symm ▸ c) (t k),r,l⟩
    have n : i ≠ j := fun a => c (by rw [←a,r,e])
    obtain ⟨v,a,b,y,z⟩ := h u i j n
    refine ⟨v,?_,(y i n).trans r,?_⟩
    · intro k k'
      rcases Finset.mem_insert.mp k' with rfl|k'
      · rw [a,r,change d c p]
      rw [y k (by rintro rfl; contradiction),t k k']
    intro b0
    have q := l b0
    funext k
    by_cases k' : k = j
    · rw [k',b,q,b0,mul_one]
    rw [z _ k',q]

theorem Acts.set [Finite I] (h : Acts A B) (d : Nat.card Z = 2) (w : W) {i : I} (p : A w i ≠ 1)
    (f : I → Z) (e : f i ≠ 1) :
    ∃ v, A v = f ∧ (B w i = 1 → B v = B w) := by
  letI := Fintype.ofFinite I
  obtain ⟨v,t,_,l⟩ := h.fill d w p f (equal d e p) Finset.univ
  exact ⟨v,funext (fun k => t k (Finset.mem_univ _)),l⟩

end Binary
end QIso.Supplement.Index
