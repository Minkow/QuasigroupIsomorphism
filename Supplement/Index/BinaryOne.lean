import Supplement.Index.BinaryColumn
import Supplement.Index.TwoRows

/-!
# Dependent binary rows

A zero second row remains zero during column elimination. A first
row can then be freely prescribed as any nonzero row. Row additions
give the three disjoint positions for it.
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
variable {A B : W → I → Z} {i j : I} [Finite I] [Finite W]


def Adds (A B : W → I → Z) := ∀ w, ∃ v, A v = A w ∧ B v = B w * A w

omit [Finite W] in
theorem reach (h : Acts A B) (d : Nat.card Z = 2) (w : W) (m : A w i ≠ 1) (n : B w = 1)
    (f : I → Z) (p : f ≠ 1) : ∃ u, A u = f ∧ B u = 1 := by
  obtain ⟨v,a,b⟩ := h.set d w m (fun _ => A w i) m
  have c : B v = 1 := (b (by rw [n]; rfl)).trans n
  have nz : ∃ j, f j ≠ 1 := by
    by_contra! y
    exact p (funext y)
  obtain ⟨j,z⟩ := nz
  obtain ⟨u,l,r⟩ := h.set d v (i := j) (by rw [a]; exact m) f z
  exact ⟨u,l,(r (by rw [c]; rfl)).trans c⟩

theorem three (h : Acts A B) (d : Nat.card Z = 2) (left : Adds A B) (right : Adds B A)
    (w : W) (m : A w i ≠ 1) (n : B w = 1) :
    3 * (2 ^ Nat.card I - 1) ≤ Nat.card W := by
  letI := Nat.finite_of_card_ne_zero (d.trans_ne (by decide))
  let U := ExceptAt (1 : I → Z)
  choose f a b using fun x : U => reach h d w m n x.val x.property
  choose g c l using fun x : U => left (f x)
  choose k p q using fun x : U => right (g x)
  have r (x : U) : A (g x) = x.val := (c x).trans (a x)
  have s (x : U) : B (g x) = x.val := by rw [l,a,b,one_mul]
  have t (x : U) : B (k x) = x.val := (p x).trans (s x)
  have y (x : U) : A (k x) = 1 := by
    rw [q,r,s]
    funext i
    exact square d _
  have inj (P : W → I → Z) (φ : U → W) (v : ∀ x, P (φ x) = x.val) :
      Function.Injective φ := fun x z e =>
    Subtype.ext ((v x).symm.trans ((congrArg P e).trans (v z)))
  have u : Function.Injective (Sum.elim f (Sum.elim g k)) := by
    apply (inj A f a).sumElim
    · exact (inj A g r).sumElim (inj B k t)
        (fun x z e => x.property (by rw [←r x,e,y]))
    intro x z e
    cases z with
    | inl v =>
      change f x = g v at e
      exact v.property (by rw [←s v,←e,b])
    | inr v =>
      change f x = k v at e
      exact v.property (by rw [←t v,←e,b])
  have e := Nat.card_le_card_of_injective _ u
  have ne : Nat.card U = 2 ^ Nat.card I - 1 := by
    unfold U
    rw [except_card,Nat.card_fun,d]
  rw [Nat.card_sum,Nat.card_sum,ne] at e
  omega

end Binary
end QIso.Supplement.Index
