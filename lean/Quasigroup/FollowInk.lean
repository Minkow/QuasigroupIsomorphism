import Quasigroup.FollowGuard

/-! Every unary restriction is a rectangular binary relation on the two tables. Keeping the relation avoids a heterogeneous list of color types. -/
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

structure Ink (α : Type u) extends Guard α where
  fit : α → α → Prop
  square : ∀ {x y z w}, fit x w → fit y w → fit y z → fit x z
  test : ∀ g : Perm α, g ∈ accepts ↔ ∀ x, fit x (g x)

namespace Ink
variable (a b : Ink α)

def free (α : Type u) : Ink α where
  toGuard := .all α
  fit _ _ := True
  square _ _ _ := trivial
  test _ := iff_of_true trivial (fun _ => trivial)

def color (A B : Set α) : Ink α where
  toGuard := .color A B
  fit x y := x ∈ A ↔ y ∈ B
  square e d w := e.trans (d.symm.trans w)
  test _ := Iff.rfl

def point (p q : α) : Ink α where
  toGuard := .point p q
  fit x y := x = p ↔ y = q
  square e d w := e.trans (d.symm.trans w)
  test g := by
    change g p = q ↔ _
    exact ⟨fun u x => u ▸ g.injective.eq_iff.symm,fun h => (h p).mp rfl⟩

def meet : Ink α where
  toGuard := a.toGuard.meet b.toGuard
  fit x y := a.fit x y ∧ b.fit x y
  square e d w := ⟨a.square e.1 d.1 w.1,b.square e.2 d.2 w.2⟩
  test g := by
    change (g ∈ a.accepts ∧ g ∈ b.accepts) ↔ _
    rw [a.test,b.test,forall_and]

def every {I : Type v} (d : I → Ink α) : Ink α where
  toGuard := Guard.every fun i => (d i).toGuard
  fit x y := ∀ i, (d i).fit x y
  square e u w i := (d i).square (e i) (u i) (w i)
  test g := ⟨fun t x i => ((d i).test g).mp (t i) x,
    fun h i => ((d i).test g).mpr fun x => h x i⟩

end Ink

end QIso.Follow

