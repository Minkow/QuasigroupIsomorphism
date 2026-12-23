import Supplement.MoveOne

/-!
# Restricting an isometry to a small displacement

For a linear map p the proposed transformation is g on the p component
and the identity on the remainder. The cross-term equation is sufficient
even when the image of p is degenerate.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Submodule Polar
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V} {g : V ≃ₗ[K] V}

def delta (g : V ≃ₗ[K] V) : End K V := g.toLinearMap - LinearMap.id

theorem delta_apply (x : V) : delta g x = g x - x := rfl

theorem fixed (h : g ∈ fullGroup O) (x z : V) (e : g z = z) :
    O.B (delta g x) z = 0 := by
  have t := h.1 x z
  rw [e] at t
  rw [delta_apply,O.B.sub_left,t,sub_self]

theorem fixed_of_orth (h : g ∈ fullGroup O) (z : V)
    (e : ∀ x, O.B (delta g x) z = 0) : g z = z := by
  apply sub_eq_zero.mp
  apply O.B.right_reg
  intro t
  obtain ⟨x,rfl⟩ := g.surjective t
  have m := e x
  rw [delta_apply,O.B.sub_left,sub_eq_zero] at m
  rw [O.B.sub_right,h.1 x z,m,sub_self]

def patch (g : V ≃ₗ[K] V) (p : End K V) : End K V :=
  g.toLinearMap.comp p + (LinearMap.id - p)

theorem patch_apply (p : End K V) (x : V) : patch g p x = g (p x) + (x - p x) := rfl

theorem patch_delta (p : End K V) (x : V) : patch g p x - x = delta g (p x) := by
  rw [patch_apply,delta_apply]
  abel

variable {p : End K V} (h : g ∈ fullGroup O)
  (cross : ∀ x y, O.B (delta g (p x)) (y - p y) = 0)
include h cross

theorem patch_form (x y : V) : O.B (patch g p x) (patch g p y) = O.B x y := by
  have t (u v : V) : O.B (g (p u)) (v - p v) = O.B (p u) (v - p v) := by
    have e := cross u v
    rwa [delta_apply,O.B.sub_left,sub_eq_zero] at e
  have q : O.B (x-p x) (g (p y)) = O.B (x-p x) (p y) := by
    rw [O.B.swap (g (p y)),t,←O.B.swap]
  rw [patch_apply,patch_apply,O.B.add_left,O.B.add,h.1 (p x) (p y),t,O.B.add,q,
    ←O.B.add,←O.B.add,←O.B.add_left,add_sub_cancel,add_sub_cancel]

theorem patch_value (x : V) : O.q (patch g p x) = O.q x := by
  cases m : O.marked with
  | false => rw [(O.plain m).1]; rfl
  | true =>
    have t := cross x x
    rw [delta_apply,O.B.sub_left,sub_eq_zero] at t
    rw [patch_apply,(O.extra m).2.2,h.2 (p x),t,←(O.extra m).2.2,add_sub_cancel]

theorem patch_isometry [Finite V] :
    ∃ r ∈ fullGroup O, ∀ x, r x = patch g p x := by
  have inj : Function.Injective (patch g p) := by
    intro x y e
    apply sub_eq_zero.mp
    apply O.B.reg
    intro z
    rw [O.B.sub_left,←patch_form h cross,←patch_form h cross y z,e,sub_self]
  exact ⟨LinearEquiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    ⟨patch_form h cross,patch_value h cross⟩,fun _ => rfl⟩

end QIso.Supplement.Isometry
