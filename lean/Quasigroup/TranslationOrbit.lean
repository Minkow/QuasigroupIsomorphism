import Mathlib.GroupTheory.GroupAction.Quotient

/-! Coordinates on a possibly nonfree abelian orbit. Only their
values under characters trivial on the stabilizer are intrinsic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {X : Type w} [AddAction A X] [MulAction G X]
  {R : Type r} [AddCommGroup R] {Z : Type s} {n : ℕ}

abbrev Names (A : Type v) [AddCommGroup A] (X : Type w) [AddAction A X] :=
  AddAction.orbitRel.Quotient A X

def name (A : Type v) [AddCommGroup A] {X : Type w} [AddAction A X] (x : X) : Names A X :=
  Quotient.mk _ x

def origin (i : Names A X) := Quotient.out i

@[simp] theorem origin_name (i : Names A X) : name A (origin i) = i :=
  Quotient.out_eq i

theorem name_eq (x y : X) :
    name A x = name A y ↔ ∃ a : A, a +ᵥ y = x :=
  (Quotient.eq (r := AddAction.orbitRel A X)).trans
    (AddAction.orbitRel_apply.trans AddAction.mem_orbit_iff)

@[simp] theorem own (x : X) (a : A) : name A (a +ᵥ x) = name A x :=
  (name_eq _ _).mpr ⟨a,rfl⟩

theorem name_fiber (i : Names A X) (x : X) :
    name A x = i ↔ ∃ a : A, a +ᵥ origin i = x := by
  rw [←name_eq,origin_name]

theorem translated (i : Names A X) {x : X} (h : name A x = i) (a : A) :
    a +ᵥ x = x ↔ a +ᵥ origin i = origin i := by
  obtain ⟨b,rfl⟩ := (name_fiber i _).mp h
  rw [←add_vadd,add_comm,add_vadd]
  exact (AddAction.bijective b).1.eq_iff

def coord (A : Type v) [AddCommGroup A] {X : Type w} [AddAction A X] (x : X) : A :=
  ((name_fiber (name A x) x).mp rfl).choose

theorem coordinate (x : X) :
    coord A x +ᵥ origin (name A x) = x :=
  ((name_fiber (name A x) x).mp rfl).choose_spec

structure Normalizer (G : Type u) [Group G] (A : Type v) [AddCommGroup A]
    (X : Type w) [AddAction A X] [MulAction G X] where
  ρ : G →* AddAut A
  act : ∀ g : G, ∀ a : A, ∀ x : X, g • (a +ᵥ x) = ρ g a +ᵥ g • x

namespace Normalizer
variable (d : Normalizer G A X)

def move (_d : Normalizer G A X) (g : G) (i : Names A X) := name A (g • origin i)

theorem map_name (g : G) (x : X) : d.move g (name A x) = name A (g • x) := by
  have h : d.ρ g (coord A x) +ᵥ g • origin (name A x) = g • x := by
    rw [←d.act,coordinate]
  exact ((name_eq _ _).mpr ⟨_,h⟩).symm

theorem moves (g h : G) (i : Names A X) :
    d.move g (d.move h i) = d.move (g*h) i := by
  unfold move
  rw [mul_smul]
  exact d.map_name g _

theorem zero (i : Names A X) : d.move 1 i = i := by
  unfold move
  rw [one_smul,origin_name]

end Normalizer
end QIso.Shifts
