import Quasigroup.RecordGoals

/-! Individual record comparisons need not arise from a given action.
Identities, composition and inverses produce one via formal translates. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]

structure Relation (G : Type u) [Group G] (R : Type v) where
  allows : R → R → G → Prop
  ident : ∀ x, allows x x 1
  back : ∀ {x y g}, allows x y g → allows y x g⁻¹
  compose : ∀ {x y z g h}, allows x y g → allows y z h → allows x z (h*g)

namespace Relation
variable {R : Type v} (A : Relation G R)

def equivalent (p q : G × R) := A.allows p.2 q.2 (q.1⁻¹*p.1)

def classes : Setoid (G × R) where
  r := A.equivalent
  iseqv := by
    refine ⟨fun p => ?_,fun {p q} h => ?_,fun {p q t} a b => ?_⟩
    · simp only [equivalent,inv_mul_cancel,A.ident]
    · unfold equivalent at *
      simpa only [mul_inv_rev,inv_inv] using A.back h
    unfold equivalent at *
    simpa only [mul_assoc,mul_inv_cancel_left] using A.compose a b

abbrev Class := Quotient A.classes

def tag (g : G) (x : R) : A.Class := Quotient.mk _ (g,x)

theorem tag_eq (g h : G) (x y : R) :
    A.tag g x = A.tag h y ↔ A.allows x y (h⁻¹*g) :=
  by
    change Quotient.mk A.classes (g,x) = Quotient.mk A.classes (h,y) ↔ _
    exact ⟨fun e => Quotient.exact e,fun t => Quotient.sound t⟩

theorem represent (p : A.Class) : ∃ g x, A.tag g x = p :=
  Quotient.inductionOn p (fun t => ⟨t.1,t.2,rfl⟩)

def move (g : G) : A.Class → A.Class :=
  Quotient.map (fun t => (g*t.1,t.2)) (fun p q h => by
    change A.allows p.2 q.2 ((g*q.1)⁻¹*(g*p.1))
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact h)

instance action : MulAction G A.Class where
  smul := A.move
  one_smul p := by
    obtain ⟨g,x,rfl⟩ := A.represent p
    change A.tag (1*g) x = A.tag g x
    rw [one_mul]
  mul_smul a b p := by
    obtain ⟨g,x,rfl⟩ := A.represent p
    change A.tag (a*b*g) x = A.tag (a*(b*g)) x
    rw [mul_assoc]

theorem transported (a g h : G) (x y : R) :
    a • A.tag g x = A.tag h y ↔ A.allows x y (h⁻¹*(a*g)) :=
  A.tag_eq _ _ _ _

theorem original (g : G) (x y : R) :
    g • A.tag 1 x = A.tag 1 y ↔ A.allows x y g := by
  rw [A.transported,mul_one,inv_one,one_mul]

theorem translated_point (a b r : G) (x y : R) (S : List G) (g : G) :
    (point r S (A.tag a x) (A.tag b y)).accepts g ↔
      g ∈ coset r (groupOf S) ∧ A.allows x y (b⁻¹*(g*a)) :=
  and_congr_right fun _ => A.transported _ _ _ _ _

end Relation
end QIso.Records
