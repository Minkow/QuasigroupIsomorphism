import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Abel

/-! The eight-row constraints are sufficient for the triple test over any
abelian coefficient group, with repetitions and without division by p. -/
namespace QIso.Shifts
open Function
variable {I A R : Type*} [AddCommGroup A] [AddCommGroup R]

abbrev Four (I : Type*) := (I × I) × (I × I)
abbrev Eight (I : Type*) := Four I × Four I

def four (v : I → R) (i : Four I) := v i.1.1 + v i.1.2 + v i.2.1 + v i.2.2
def delta (v : I → R) (e : Eight I) := four v e.1 - four v e.2
def diff (s : I → I) (v : I → R) (x : I) := v (s x) - v x

def signs (s t u : I → I) (x : I) : Eight I :=
  (((u (t (s x)), s x), (t x,u x)), ((t (s x), u (s x)),(u (t x),x)))

theorem expand (s t u : I → I) (v : I → R) (x : I) :
    diff s (diff t (diff u v)) x = delta v (signs s t u x) := by
  simp only [diff,delta,four,signs]
  abel

theorem delta_add (v w : I → R) (e : Eight I) :
    delta (v+w) e = delta v e + delta w e := by
  simp only [delta,four,Pi.add_apply]
  abel

theorem delta_sub (v w : I → R) (e : Eight I) :
    delta (v-w) e = delta v e - delta w e := by
  simp only [delta,four,Pi.sub_apply]
  abel

def imageRows (L : I → A →+ R) : A →+ (I → R) where
  toFun a i := L i a
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def compatible (L : I → A →+ R) : AddSubgroup (I → R) :=
  AddSubgroup.ofSub (fun v => ∀ e, delta L e = 0 → delta v e = 0)
    ⟨0,fun _ _ => by simp [delta,four]⟩
    (fun _ hv _ hw e he => by rw [← sub_eq_add_neg, delta_sub, hv _ he, hw _ he,sub_self])

theorem delta_eval (L : I → A →+ R) (e : Eight I) (a : A) :
    delta (imageRows L a) e = delta L e a := rfl

theorem rows_le (L : I → A →+ R) : (imageRows L).range ≤ compatible L := by
  rintro _ ⟨a,rfl⟩ e he
  rw [delta_eval, he]
  rfl

/-- The order of the pullbacks in signs is forced by operator composition. -/
theorem triple (L : I → A →+ R) (s t u : I → I)
    (hL : diff s (diff t (diff u L)) = 0) {v : I → R} (hv : v ∈ compatible L) :
    diff s (diff t (diff u v)) = 0 := by
  funext x
  rw [expand]
  apply hv
  rw [← expand, hL]; rfl

def mapFour (s : I → I) (i : Four I) : Four I :=
  ((s i.1.1,s i.1.2),(s i.2.1,s i.2.2))

def mapEight (s : I → I) (e : Eight I) : Eight I := (mapFour s e.1,mapFour s e.2)

theorem delta_pull (s : I → I) (v : I → R) (e : Eight I) :
    delta (fun i => v (s i)) e = delta v (mapEight s e) := rfl

theorem relation_image (L : I → A →+ R) (s : I → I) (T : A → A)
    (h : ∀ i a, L (s i) a = L i (T a)) {e : Eight I} (he : delta L e = 0) :
    delta L (mapEight s e) = 0 := by
  ext a
  change delta L (mapEight s e) a = 0
  rw [← delta_eval, ← delta_pull]
  change delta (fun i => L (s i) a) e = 0
  simp_rw [h]
  exact (delta_eval L e (T a)).trans (by rw [he]; rfl)

theorem compatible_image (L : I → A →+ R) (s : I → I) (T : A → A)
    (h : ∀ i a, L (s i) a = L i (T a)) {v : I → R} (hv : v ∈ compatible L) :
    (fun i => v (s i)) ∈ compatible L :=
  fun _ he => hv _ (relation_image L s T h he)

theorem image_stable (L : I → A →+ R) (s : I → I) (T : A → A)
    (h : ∀ i a, L (s i) a = L i (T a)) {v : I → R} (hv : v ∈ (imageRows L).range) :
    (fun i => v (s i)) ∈ (imageRows L).range := by
  obtain ⟨a,rfl⟩ := hv
  exact ⟨T a,funext fun i => (h i a).symm⟩

end QIso.Shifts
