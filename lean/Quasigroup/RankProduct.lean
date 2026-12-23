import Quasigroup.RankCriterion

/-! The full rank test permits unequal component fields. No common
choice of coordinates on different simple components is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
open Module LinearMap
universe u v w l s t
variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
    {ι : Type w} {J : Type l} {K : J → Type s} {D : J → Type t}
    [∀ i, Field (K i)] [∀ i, AddCommGroup (D i)] [∀ i, Module (K i) (D i)]
    [∀ i, FiniteDimensional (K i) (D i)]

namespace Ranks

theorem each (P Q : ∀ i, End (K i) (D i)) (hp : P*P=P) (hq : Q*Q=Q) :
    (∃ a : (∀ i, End (K i) (D i))ˣ, P*a.val = a.val*Q) ↔
      ∀ i, finrank (K i) (LinearMap.range (P i)) = finrank (K i) (LinearMap.range (Q i)) := by
  have eq (i : J) := criterion (P := P i) (Q := Q i) (congrFun hp i) (congrFun hq i)
  constructor
  · rintro ⟨a,ha⟩ i
    exact (eq i).mp ⟨⟨a.val i,a.inv i,congrFun a.val_inv i,congrFun a.inv_val i⟩,congrFun ha i⟩
  intro h
  choose a ha using fun i => (eq i).mpr (h i)
  exact ⟨⟨fun i => (a i).val,fun i => (a i).inv,funext fun i => (a i).val_inv,
    funext fun i => (a i).inv_val⟩,funext ha⟩

end Ranks

namespace Block

def double [StarRing (End k V)] (X : ι → End k V) : ι ⊕ ι → End k V :=
  Sum.elim X (adj X)

variable [StarRing (End k V)] (X Y : ι → End k V)

theorem test (a : (End k V)ˣ) : Intertwines (double X) (double Y) a ↔ Both X Y a :=
  ⟨fun h => ⟨fun i => h (.inl i),fun i => h (.inr i)⟩,
    fun h i => by cases i with | inl i => exact h.1 i | inr i => exact h.2 i⟩

theorem rank_test
    (π : algebra (double X) (double Y) →+* (∀ i, End (K i) (D i)))
    (onto : Function.Surjective π) (nil : ∀ x, π x = 0 → IsNilpotent x) :
    (∃ a, Both X Y a) ↔
    ∀ i, finrank (K i) (LinearMap.range (π (second (double X) (double Y)) i)) =
      finrank (K i) (LinearMap.range (π (first (double X) (double Y)) i)) := by
  rw [← show (∃ a, Intertwines (double X) (double Y) a) ↔ ∃ a, Both X Y a from
    exists_congr (test X Y),through_nil _ _ π onto nil]
  exact Ranks.each _ _ (by rw [← map_mul,second_sq]) (by rw [← map_mul,first_sq])

end Block
end QIso.Congruence
