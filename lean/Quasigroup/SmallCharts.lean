import Quasigroup.FreshList
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# What a small coordinate chart must supply (§5)

Use labelled formal expressions as the rank ground set. Allow atoms, edges,
sums of adjacent edges, and the four letters in a comparison of two sums. Every requested
coordinate calculation has at most six input atoms. Different charts
can take values in unrelated additive groups. We use no global linear
representation and no formula for the value of a long word.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry
open Finset
universe u

inductive Term (A : Type u) where
  | atom (v : A)
  | edge (a b v : A)
  | pair (a b v w : A)
  | four (v w x y : A)
  deriving DecidableEq

namespace Term
variable {A : Type u}

def Uses (S : Finset A) : Term A → Prop
  | atom v => v ∈ S
  | edge a b v => a ∈ S ∧ b ∈ S ∧ v ∈ S
  | pair a b v w => a ∈ S ∧ b ∈ S ∧ v ∈ S ∧ w ∈ S
  | four v w x y => v ∈ S ∧ w ∈ S ∧ x ∈ S ∧ y ∈ S

def value {V : Type*} [AddCommGroup V] (f : A → V) : Term A → V
  | atom v => f v
  | edge a b v => f b - f a + f v
  | pair a b v w => f b - f a + (f v + f w)
  | four v w x y => (f v + f w) + (f x + f y)

theorem Uses.up {S T : Finset A} {x : Term A} (h : Uses S x) (le : S ⊆ T) : Uses T x := by
  cases x with
  | atom => exact le h
  | edge => exact ⟨le h.1,le h.2.1,le h.2.2⟩
  | pair | four => exact ⟨le h.1,le h.2.1,le h.2.2.1,le h.2.2.2⟩

end Term
open Term
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]

/-- A chart certifies only local zero tests and span inclusions.
The relation `plus` need only contain the sums used on single axes. -/
structure Chart (R : Rank (Term A)) (plus : A → A → A → Prop) (S : Finset A) where
  V : Type
  [group : AddCommGroup V]
  f : A → V
  inj : Set.InjOn f ↑S
  zero : f 0 = 0
  neg : ∀ a ∈ S, -a ∈ S → f (-a) = -f a
  sum : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, plus a b c → f a + f b = f c
  null : ∀ t : Term A, Uses S t → (R.r {t} = 0 ↔ value f t = 0)
  span : ∀ (t : Term A) (D : Finset (Term A)), Uses S t → (∀ x ∈ D, Uses S x) →
    (∀ M : AddSubgroup V, (∀ x ∈ D, value f x ∈ M) → value f t ∈ M) → R.Has D t

attribute [instance] Chart.group

structure Atlas (A : Type u) [DecidableEq A] [Zero A] [InvolutiveNeg A] where
  R : Rank (Term A)
  plus : A → A → A → Prop
  charts : ∀ S : Finset A, S.card ≤ 6 → Nonempty (Chart R plus S)

namespace Atlas
variable (P : Atlas A)

abbrev points := P.R.pull atom

def get (S : Finset A) (h : S.card ≤ 6) := Classical.choice (P.charts S h)

/-- Only the original points are required to be numerous. -/
def Room (s : ℕ) := ∃ D : Finset A, 400*s+10 ≤ P.points.r D

theorem local_span {S : Finset A} {t : Term A} (ht : Uses S t) :
    P.R.Has (S.image atom) t := by
  cases t with
  | atom a => exact P.R.member (mem_image_of_mem _ ht)
  | edge a b v =>
    let F := ({a,b,v} : Finset A)
    let C := P.get F (card_le_three.trans (by decide))
    apply Rank.Has.up (S := F.image atom) _ (image_mono _ (insert_subset ht.1
      (insert_subset ht.2.1 (singleton_subset_iff.mpr ht.2.2))))
    apply C.span _ _ (by simp [Uses,F])
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact ha
    intro M h
    exact M.add_mem (M.sub_mem (h (atom b) (mem_image_of_mem _ (by simp [F])))
      (h (atom a) (mem_image_of_mem _ (by simp [F]))))
      (h (atom v) (mem_image_of_mem _ (by simp [F])))
  | pair a b v w =>
    let F := ({a,b,v,w} : Finset A)
    have small : F.card ≤ 6 := by
      have h := card_insert_le a ({b,v,w} : Finset A)
      have q : ({b,v,w} : Finset A).card ≤ 3 := card_le_three
      unfold F
      omega
    let C := P.get F small
    apply Rank.Has.up (S := F.image atom) _ (image_mono _ (insert_subset ht.1
      (insert_subset ht.2.1 (insert_subset ht.2.2.1 (singleton_subset_iff.mpr ht.2.2.2)))))
    apply C.span _ _ (by simp [Uses,F])
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact ha
    intro M h
    have step (x : A) (hx : x ∈ F) : C.f x ∈ M := h (atom x) (mem_image_of_mem _ hx)
    exact M.add_mem (M.sub_mem (step b (by simp [F])) (step a (by simp [F])))
      (M.add_mem (step v (by simp [F])) (step w (by simp [F])))
  | four a b v w =>
    let F := ({a,b,v,w} : Finset A)
    have small : F.card ≤ 6 := by
      have h := card_insert_le a ({b,v,w} : Finset A)
      have q : ({b,v,w} : Finset A).card ≤ 3 := card_le_three
      unfold F
      omega
    let C := P.get F small
    apply Rank.Has.up (S := F.image atom) _ (image_mono _ (insert_subset ht.1
      (insert_subset ht.2.1 (insert_subset ht.2.2.1 (singleton_subset_iff.mpr ht.2.2.2)))))
    apply C.span _ _ (by simp [Uses,F])
    · intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact ha
    intro M h
    have step (x : A) (hx : x ∈ F) : C.f x ∈ M := h (atom x) (mem_image_of_mem _ hx)
    exact M.add_mem (M.add_mem (step a (by simp [F])) (step b (by simp [F])))
      (M.add_mem (step v (by simp [F])) (step w (by simp [F])))

end Atlas
end QIso.Geometry
