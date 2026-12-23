import Quasigroup.FollowInk

/-! The partial multiplication and color tests form a coset even when both known point sets are proper subsets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
omit [Fintype α]
variable {f g r : Perm α} {x y : α}

def Guard.On (a : Guard α) (S : Finset α) :=
  ∀ ⦃f g : Perm α⦄, (∀ x ∈ S, f x = g x) → f ∈ a.accepts → g ∈ a.accepts

theorem Guard.On.mono {a : Guard α} {S T : Finset α} (h : a.On S) (e : S ⊆ T) : a.On T :=
  fun _ _ t => h fun x hx => t x (e hx)

theorem Guard.On.meet {a b : Guard α} {S : Finset α} (h : a.On S) (e : b.On S) :
    (a.meet b).On S := fun _ _ d w => ⟨h d w.1,e d w.2⟩

structure Rows (H : Stage P) (K : Stage Q) (a : Ink α) (f : Perm α) : Prop where
  range : f '' (H.S : Set α) = ↑K.S
  product : ∀ x ∈ H.S, ∀ y ∈ H.S, f (P.mul x y) = Q.mul (f x) (f y)
  labels : ∀ x ∈ H.S, a.fit x (f x)

namespace Rows
variable {a : Ink α}
theorem carries (h : Rows H K a f) (x : α) : x ∈ H.S ↔ f x ∈ K.S := by
  change x ∈ H.S ↔ f x ∈ (K.S : Set α)
  rw [← h.range]
  exact ⟨fun t => ⟨x,t,rfl⟩,by rintro ⟨z,hz,e⟩; exact f.injective e ▸ hz⟩

theorem back (h : Rows H K a f) (m : y ∈ K.S) : f⁻¹ y ∈ H.S :=
  (h.carries _).mpr (by rwa [Perm.apply_inv_self])

theorem reverse (h : Rows H K a f) {x y : α} (i : x ∈ K.S) (j : y ∈ K.S) :
    f⁻¹ (Q.mul x y) = P.mul (f⁻¹ x) (f⁻¹ y) := by
  apply f.injective
  rw [h.product _ (h.back i) _ (h.back j),Perm.apply_inv_self,Perm.apply_inv_self,
    Perm.apply_inv_self]

theorem triple (u : Rows H K a f) (v : Rows H K a g) (w : Rows H K a r) :
    Rows H K a (f*g⁻¹*r) := by
  have good := fun x hx => v.back ((w.carries x).mp hx)
  constructor
  · change (f ∘ g.symm ∘ r) '' (H.S : Set α) = _
    rw [Set.image_comp,Set.image_comp,w.range,← v.range,g.symm_image_image,u.range,v.range]
  · intro x i y j
    simp only [Perm.mul_apply,w.product x i y j,
      v.reverse ((w.carries _).mp i) ((w.carries _).mp j),u.product _ (good x i) _ (good y j)]
  intro x i
  have b := v.labels _ (good x i)
  rw [Perm.apply_inv_self] at b
  exact a.square (w.labels x i) b (u.labels _ (good x i))

end Rows

end QIso.Follow

