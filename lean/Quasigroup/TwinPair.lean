import Quasigroup.NormalWitness
import Mathlib.GroupTheory.Index

/-! A subdirect pair with the given joint group as its domain.
The intersection of two inverse images has the product index bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


structure Pair (G A B : Type*) [Group G] [Group A] [Group B] where
  x : G →* A
  y : G →* B
  left : Function.Surjective x
  right : Function.Surjective y
  faithful : ∀ g, x g = 1 → y g = 1 → g = 1

namespace Pair
variable (T : Pair G A B)

def flip : Pair G B A := ⟨T.y,T.x,T.right,T.left,fun g a b => T.faithful g b a⟩

theorem ext {a b : G} (x : T.x a = T.x b) (y : T.y a = T.y b) : a = b := by
  apply inv_mul_eq_one.mp
  apply T.faithful <;> simp [x,y]

def both (R : Subgroup A) (S : Subgroup B) : Subgroup G := R.comap T.x ⊓ S.comap T.y

theorem price : (T.both R S).index ≤ R.index * S.index := by
  apply index_inf_le.trans
  rw [R.index_comap_of_surjective T.left,S.index_comap_of_surjective T.right]

theorem normal (a : R.Normal) (b : S.Normal) : (T.both R S).Normal :=
  ⟨fun x h g => ⟨(a.comap T.x).conj_mem x h.1 g,(b.comap T.y).conj_mem x h.2 g⟩⟩

def first (R : Subgroup A) (S : Subgroup B) : T.both R S →* R :=
  (T.x.comp (T.both R S).subtype).codRestrict R (fun g => g.property.1)

def second (R : Subgroup A) (S : Subgroup B) : T.both R S →* S :=
  (T.y.comp (T.both R S).subtype).codRestrict S (fun g => g.property.2)

end Pair

end QIso.Twins
