import Mathlib.Algebra.Group.Hom.Basic

/-! Evaluate the three shear identities directly on triples of an
arbitrary abelian group. No field, finiteness or order hypothesis is used. -/
set_option autoImplicit false
namespace QIso.Corners
universe u
variable {U : Type u} [AddCommGroup U]

structure Pair (U : Type u) [AddCommGroup U] where
  a : U →+ U
  b : U →+ U
  d : U →+ U
  e : U →+ U

namespace Pair
variable (P : Pair U)

def act (w : U × U) := (P.a w.1+P.b w.2,P.d w.1+P.e w.2)
def left (w : U × U × U) := (P.a w.1+P.b w.2.1,P.d w.1+P.e w.2.1,w.2.2)
def right (w : U × U × U) := (w.1,P.a w.2.1+P.b w.2.2,P.d w.2.1+P.e w.2.2)
def outer (w : U × U × U) := (P.a w.1+P.b w.2.2,w.2.1,P.d w.1+P.e w.2.2)

structure Laws : Prop where
  target : ∀ w, P.left (P.outer w) = P.outer (P.left w)
  source : ∀ w, P.outer (P.right w) = P.right (P.outer w)
  chain : ∀ w, P.left (P.right w) = P.outer (P.right (P.left w))
  onto : Function.Surjective P.act

namespace Laws
variable {P} (h : P.Laws)
include h

theorem ab (x : U) : P.a (P.b x) = P.b x := by
  simpa [left,outer] using congrArg Prod.fst (h.target (0,0,x))

theorem db (x : U) : P.d (P.b x) = 0 := by
  simpa [left,outer] using congrArg (fun v => v.2.1) (h.target (0,0,x))

theorem ed (x : U) : P.e (P.d x) = P.d x := by
  simpa [right,outer] using congrArg (fun v => v.2.2) (h.source (0,x,0))

theorem bd (x : U) : P.b (P.d x) = 0 := by
  simpa [right,outer] using congrArg Prod.fst (h.source (0,x,0))

theorem aa (x : U) : P.a (P.a x) = P.a x := by
  simpa [left,right,outer,h.bd] using congrArg Prod.fst (h.chain (x,0,0)).symm

theorem ee (x : U) : P.e (P.e x) = P.e x := by
  simpa [left,right,outer] using congrArg (fun v => v.2.2) (h.chain (0,0,x)).symm

theorem diag (x : U) : P.a x = x ∧ P.e x = x := by
  obtain ⟨⟨y,z⟩,e⟩ := h.onto (x,x)
  have t := Prod.mk.inj e
  constructor
  · rw [←show P.a y+P.b z = x from t.1,map_add,h.aa,h.ab]
  rw [←show P.d y+P.e z = x from t.2,map_add,h.ed,h.ee]

theorem bb (x : U) : P.b (P.b x) = P.b x := by
  simpa [left,right,outer,show ∀ y, P.e y = y from fun y => (h.diag y).2]
    using congrArg Prod.fst (h.chain (0,0,x))

theorem dd (x : U) : P.d (P.d x) = -P.d x := by
  have e : P.d x + P.d (P.d x) = 0 := by
    simpa [left,right,outer,show ∀ y, P.a y = y from fun y => (h.diag y).1,
      show ∀ y, P.e y = y from fun y => (h.diag y).2]
      using congrArg (fun v => v.2.2) (h.chain (x,0,0)).symm
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans e)

end Laws

end Pair
end QIso.Corners
